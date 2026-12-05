module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiva Groskin, "High-Precision
   Approximation of Riemann Zeros via the Truncated Weil Form", arXiv:2605.20224,
   https://arxiv.org/abs/2605.20224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2605_20224.GalerkinMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier–Mellin Zero Equivalence, Multi-Zero Sensitivity, and Local Spacing Rescaling

This module formalizes the even-sector function reconstruction on `[0, L]`, its orthonormal cosine
basis expansion and Parseval isometry, the multiplicative profile on `[λ⁻¹, λ]` (`c = λ²`,
`L = 2 log λ = log c`) and its Fourier–Mellin transform via Mathlib's `mellin`, the exact change of
variables identifying real zeros of the Fourier–Mellin transform with real zeros of the cosine test
function `F_even`, the Banach-space Implicit Function Theorem construction of local zero branches
`implicitZeroMap` together with quantitative Fréchet sensitivity and multi-zero relative-rate
perturbation theory under bound saturation, Montgomery's local zero-spacing rescaling, critical-line
parameter links to `RiemannHypothesis`, and a concrete two-zero joint non-vacuity certificate at the
benchmark cutoff `c = 13` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_20224.evenBasisFun`, `Papers.arxiv_2605_20224.evenSectorFun`,
  `Papers.arxiv_2605_20224.evenBasisFun_sub_self`,
  `Papers.arxiv_2605_20224.evenSectorFun_sub_self`,
  `Papers.arxiv_2605_20224.ofReal_evenBasisFun_zero`,
  `Papers.arxiv_2605_20224.ofReal_evenBasisFun_succ`,
  `Papers.arxiv_2605_20224.integral_evenBasisFun_mul`,
  `Papers.arxiv_2605_20224.integral_evenSectorFun_mul`,
  `Papers.arxiv_2605_20224.integral_evenSectorFun_sq`: even-sector cosine basis on `[0, L]`,
  reflection symmetry, Fourier decomposition, `L²([0, L])` orthonormality, and Parseval isometry.
* `Papers.arxiv_2605_20224.multiplicativeProfile`,
  `Papers.arxiv_2605_20224.fourierMellinTransform`,
  `Papers.arxiv_2605_20224.multiplicativeProfile_inv`,
  `Papers.arxiv_2605_20224.mellinConvergent_multiplicativeProfile`,
  `Papers.arxiv_2605_20224.fourierMellinTransform_eq_setIntegral_Icc`,
  `Papers.arxiv_2605_20224.evenTestFun`, `Papers.arxiv_2605_20224.evenTestFun_neg`,
  `Papers.arxiv_2605_20224.fourierMellinTransform_ofReal`,
  `Papers.arxiv_2605_20224.fourierMellinTransform_ofReal_eq_zero_iff`,
  `Papers.arxiv_2605_20224.integral_evenSectorFun_mul_cexp_uncentered`: multiplicative profile on
  `[λ⁻¹, λ]`, global Mellin convergence, Haar integral, and exact real zero-set bridge.
* `Papers.arxiv_2605_20224.fourierMellinBasisVec`,
  `Papers.arxiv_2605_20224.fourierMellinDerivVec`,
  `Papers.arxiv_2605_20224.evenTestFun_eq_inner`,
  `Papers.arxiv_2605_20224.abs_evenTestFun_sub_le`,
  `Papers.arxiv_2605_20224.abs_evenTestFun_sub_eq_of_sub_eq_smul`,
  `Papers.arxiv_2605_20224.hasDerivAt_evenTestFun`, `Papers.arxiv_2605_20224.deriv_evenTestFun`,
  `Papers.arxiv_2605_20224.hasStrictDerivAt_fourierMellinBasisVec`,
  `Papers.arxiv_2605_20224.hasStrictFDerivAt_evenTestFun_prod`,
  `Papers.arxiv_2605_20224.implicitZeroSensitivityCLM`,
  `Papers.arxiv_2605_20224.implicitZeroMap`, `Papers.arxiv_2605_20224.implicitZeroMap_self`,
  `Papers.arxiv_2605_20224.eventually_evenTestFun_implicitZeroMap_eq`,
  `Papers.arxiv_2605_20224.eventually_evenTestFun_implicitZeroMap_eq_zero`,
  `Papers.arxiv_2605_20224.eventually_evenTestFun_eq_zero_iff`,
  `Papers.arxiv_2605_20224.hasStrictFDerivAt_implicitZeroMap`,
  `Papers.arxiv_2605_20224.hasFDerivAt_implicitZeroMap`,
  `Papers.arxiv_2605_20224.fderiv_implicitZeroMap`,
  `Papers.arxiv_2605_20224.implicitZeroSensitivity_apply`,
  `Papers.arxiv_2605_20224.implicitZeroSensitivity_single`,
  `Papers.arxiv_2605_20224.implicitZeroSensitivity_opNorm`,
  `Papers.arxiv_2605_20224.abs_zero_sub_le_of_deriv_lower_bound`,
  `Papers.arxiv_2605_20224.zeroSensitivity`,
  `Papers.arxiv_2605_20224.relativeZeroError_bounds_of_saturation`,
  `Papers.arxiv_2605_20224.tendsto_relativeZeroError_along_ray`,
  `Papers.arxiv_2605_20224.tendsto_relativeZeroError_of_lower_alignment`,
  `Papers.arxiv_2605_20224.tendsto_relativeZeroError_eq_sensitivity_ratio`: sharp `v`-Lipschitz
  bounds, IFT zero-branch construction, Fréchet sensitivity, and multi-zero rate limits.
* `Papers.arxiv_2605_20224.montgomeryRescale`, `Papers.arxiv_2605_20224.criticalLineParam`,
  `Papers.arxiv_2605_20224.montgomeryRescale_eq_mul_logScale`,
  `Papers.arxiv_2605_20224.hasDerivAt_montgomeryRescale`,
  `Papers.arxiv_2605_20224.deriv_montgomeryRescale_pos`,
  `Papers.arxiv_2605_20224.strictMonoOn_montgomeryRescale`,
  `Papers.arxiv_2605_20224.riemannHypothesis_iff_exists_criticalLineParam`,
  `Papers.arxiv_2605_20224.intendedDomain_cutoff13_nonvacuous`: Montgomery spacing rescaling,
  critical-line characterization of `RiemannHypothesis`, and two-zero `c = 13` verification.

## Source correspondence

* `\label{sec:intro}`: critical-line parameterization `1 / 2 + i γ`, connection to
  `RiemannHypothesis`, and benchmark cutoff `c = 13` (`criticalLineParam`,
  `riemannHypothesis_iff_exists_criticalLineParam`, `intendedDomain_cutoff13_nonvacuous`).
* `\label{sec:spectral-triple}`, `\label{sec:eigensolver}`: even-sector cosine
  basis on `[0, L]`, multiplicative profile on `[λ⁻¹, λ]`, CCM Fourier–Mellin transform, and exact
  real zero-set equivalence with `F_even` (`evenBasisFun`, `evenSectorFun`,
  `integral_evenBasisFun_mul`, `integral_evenSectorFun_sq`, `multiplicativeProfile`,
  `fourierMellinTransform`, `evenTestFun`, `fourierMellinTransform_ofReal`,
  `fourierMellinTransform_ofReal_eq_zero_iff`, `integral_evenSectorFun_mul_cexp_uncentered`).
* `\label{sec:multi-zero}`, `\label{prop:multi-zero-universality}`: `v`-Lipschitz continuity of the
  Fourier–Mellin test functional, IFT construction of `implicitZeroMap` and Fréchet zero-sensitivity
  derivative, non-asymptotic perturbation bound, and bound-saturation relative-rate universality
  (`fourierMellinBasisVec`, `fourierMellinDerivVec`, `abs_evenTestFun_sub_le`, `implicitZeroMap`,
  `hasStrictFDerivAt_implicitZeroMap`, `implicitZeroSensitivity_apply`,
  `implicitZeroSensitivity_opNorm`, `abs_zero_sub_le_of_deriv_lower_bound`, `zeroSensitivity`,
  `relativeZeroError_bounds_of_saturation`, `tendsto_relativeZeroError_along_ray`,
  `tendsto_relativeZeroError_of_lower_alignment`, `tendsto_relativeZeroError_eq_sensitivity_ratio`).
* `\label{sec:rmt}`: Montgomery local zero-spacing rescaling `γ ↦ γ log(γ / (2π)) / (2π)` via
  `RiemannZeta.PairCorrelation.logScale` (`montgomeryRescale`, `montgomeryRescale_eq_mul_logScale`,
  `hasDerivAt_montgomeryRescale`, `strictMonoOn_montgomeryRescale`).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real Interval Topology InnerProductSpace

namespace Papers.arxiv_2605_20224

/-! ### 1. Even-sector function reconstruction, Fourier expansion, and Parseval isometry -/

/-- The `(N + 1)`-dimensional real even-sector basis functions on `[0, L]`, given by `(√L)⁻¹` at
index `0` and `√(2 / L) * cos(2π (j + 1) y / L)` at index `j.succ` (`j : Fin N`). -/
def evenBasisFun (L : ℝ) (N : ℕ) (k : Fin (N + 1)) (y : ℝ) : ℝ :=
  Fin.cases ((Real.sqrt L)⁻¹)
    (fun j : Fin N ↦ Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * y / L)) k

/-- Definitional expansion of `evenBasisFun`. -/
theorem evenBasisFun_def (L : ℝ) (N : ℕ) (k : Fin (N + 1)) (y : ℝ) :
    evenBasisFun L N k y = Fin.cases ((Real.sqrt L)⁻¹)
      (fun j : Fin N ↦ Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * y / L))
      k := by rfl

/-- Evaluation of `evenBasisFun` at the constant mode `0`. -/
@[simp, grind =] theorem evenBasisFun_zero (L : ℝ) (N : ℕ) (y : ℝ) :
    evenBasisFun L N 0 y = (Real.sqrt L)⁻¹ := by rfl

/-- Evaluation of `evenBasisFun` at cosine mode `j.succ` (`j : Fin N`). -/
@[simp, grind =] theorem evenBasisFun_succ (L : ℝ) (N : ℕ) (j : Fin N) (y : ℝ) :
    evenBasisFun L N j.succ y =
      Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * y / L) := by rfl

/-- Continuity of `evenBasisFun L N k` on `ℝ`. -/
theorem continuous_evenBasisFun (L : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    Continuous (evenBasisFun L N k) := by
  refine Fin.cases (by rw [show evenBasisFun L N 0 = fun _ ↦ (Real.sqrt L)⁻¹ from rfl]; fun_prop)
    (fun j ↦ ?_) k
  rw [show evenBasisFun L N j.succ = fun y : ℝ ↦
    Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * y / L) from rfl]; fun_prop

/-- Reconstructed real even-sector function `∑_{k = 0}^N v_k e_k(y)` on `[0, L]`. -/
def evenSectorFun {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), v k * evenBasisFun L N k y

/-- Definitional expansion of `evenSectorFun`. -/
theorem evenSectorFun_def {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (y : ℝ) :
    evenSectorFun L v y = ∑ k : Fin (N + 1), v k * evenBasisFun L N k y := by rfl

/-- Continuity of `evenSectorFun L v` on `ℝ`. -/
theorem continuous_evenSectorFun {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) :
    Continuous (evenSectorFun L v) := by
  rw [show evenSectorFun L v = fun y ↦ ∑ k : Fin (N + 1), v k * evenBasisFun L N k y from rfl]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_evenBasisFun L N k)

/-- `evenSectorFun L` maps `0` to the zero function. -/
@[simp, grind =] theorem evenSectorFun_zero {N : ℕ} (L : ℝ) (y : ℝ) :
    evenSectorFun L (0 : EuclideanSpace ℝ (Fin (N + 1))) y = 0 := by simp [evenSectorFun_def]

/-- Additivity of `evenSectorFun L` in the coefficient vector `v`. -/
theorem evenSectorFun_add {N : ℕ} (L : ℝ) (v w : EuclideanSpace ℝ (Fin (N + 1))) (y : ℝ) :
    evenSectorFun L (v + w) y = evenSectorFun L v y + evenSectorFun L w y := by
  simp only [evenSectorFun_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `evenSectorFun L` in the coefficient vector `v`. -/
theorem evenSectorFun_smul {N : ℕ} (L c : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (y : ℝ) :
    evenSectorFun L (c • v) y = c * evenSectorFun L v y := by
  simp only [evenSectorFun_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Evaluating `evenSectorFun L` on `EuclideanSpace.single k c` gives `c * evenBasisFun L N k`. -/
@[simp, grind =] theorem evenSectorFun_single {N : ℕ} (L : ℝ) (k : Fin (N + 1)) (c y : ℝ) :
    evenSectorFun L (EuclideanSpace.single k c) y = c * evenBasisFun L N k y := by
  rw [evenSectorFun_def, Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; simp

/-- Reflection symmetry of `evenBasisFun` under `y ↦ L - y` for `L ≠ 0`. -/
theorem evenBasisFun_sub_self {L : ℝ} (hL : L ≠ 0) (N : ℕ) (k : Fin (N + 1)) (y : ℝ) :
    evenBasisFun L N k (L - y) = evenBasisFun L N k y := by
  refine Fin.cases rfl (fun j ↦ ?_) k
  simp only [evenBasisFun_succ]; congr 1
  have harg : 2 * Real.pi * ((j : ℕ) + 1 : ℝ) * (L - y) / L =
      -(2 * Real.pi * ((j : ℕ) + 1 : ℝ) * y / L) + (((j : ℕ) + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hL]; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Reflection symmetry of `evenSectorFun` under `y ↦ L - y` for `L ≠ 0`. -/
theorem evenSectorFun_sub_self {N : ℕ} {L : ℝ} (hL : L ≠ 0) (v : EuclideanSpace ℝ (Fin (N + 1)))
    (y : ℝ) : evenSectorFun L v (L - y) = evenSectorFun L v y := by
  simp only [evenSectorFun_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [evenBasisFun_sub_self hL N k y]

/-- Exact agreement of the `0`-th even basis function with `fourierBasisFun L 0`. -/
theorem ofReal_evenBasisFun_zero (L : ℝ) (N : ℕ) (y : ℝ) :
    (evenBasisFun L N 0 y : ℂ) = fourierBasisFun L 0 y := by
  rw [evenBasisFun_zero, fourierBasisFun_def]; simp

/-- Exact expression of the `(j + 1)`-th even basis function as the symmetric combination
`(√2)⁻¹ * (U_{j + 1}(y) + U_{-(j + 1)}(y))` of complex Fourier modes. -/
theorem ofReal_evenBasisFun_succ (L : ℝ) (N : ℕ) (j : Fin N) (y : ℝ) :
    (evenBasisFun L N j.succ y : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ *
      (fourierBasisFun L ((j : ℕ) + 1) y + fourierBasisFun L (-(((j : ℕ) + 1 : ℕ) : ℤ)) y) := by
  rw [evenBasisFun_succ, fourierBasisFun_def, fourierBasisFun_def]
  set θ : ℝ := 2 * Real.pi * ((j : ℕ) + 1 : ℝ) * y / L
  have hsqrt_div : (Real.sqrt (2 / L) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt L : ℂ)⁻¹ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_div, div_eq_mul_inv]
  have hsqrt2 : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), ← h2, inv_mul_cancel_left₀ hne]
  have hexp_pos : (2 * ↑Real.pi * Complex.I * ↑((j : ℤ) + 1) * ↑y / ↑L : ℂ) =
      (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
  have hexp_neg : (2 * ↑Real.pi * Complex.I * ↑(-(((j : ℕ) + 1 : ℕ) : ℤ)) * ↑y / ↑L : ℂ) =
      -(θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
  rw [Complex.ofReal_mul, hsqrt_div, Complex.ofReal_cos, Complex.cos, hexp_pos, hexp_neg]
  calc
    (Real.sqrt 2 : ℂ) * (Real.sqrt L : ℂ)⁻¹ *
        ((Complex.exp (↑θ * Complex.I) + Complex.exp (-↑θ * Complex.I)) / 2)
      = ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt L : ℂ)⁻¹ *
          (Complex.exp (↑θ * Complex.I) + Complex.exp (-↑θ * Complex.I))) := by ring
    _ = (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (↑θ * Complex.I) +
          (Real.sqrt L : ℂ)⁻¹ * Complex.exp (-↑θ * Complex.I)) := by rw [hsqrt2]; ring

private lemma continuous_fourierBasisFun (L : ℝ) (n : ℤ) : Continuous (fourierBasisFun L n) := by
  rw [show fourierBasisFun L n = fun x : ℝ ↦
      (Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * x / L) from
    funext (fourierBasisFun_def L n)]
  fun_prop

private lemma integral_evenBasisFun_zero_succ {L : ℝ} (hL : 0 < L) (N : ℕ) (n : Fin N) :
    (∫ y in (0 : ℝ)..L, evenBasisFun L N 0 y * evenBasisFun L N n.succ y) = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← intervalIntegral.integral_ofReal]
  set n₁ : ℤ := (n : ℕ) + 1
  set n₂ : ℤ := -(((n : ℕ) + 1 : ℕ) : ℤ)
  have hcast :
      (∫ y in (0 : ℝ)..L, ((evenBasisFun L N 0 y * evenBasisFun L N n.succ y : ℝ) : ℂ)) =
        ∫ y in (0 : ℝ)..L, star (fourierBasisFun L 0 y) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (fourierBasisFun L n₁ y + fourierBasisFun L n₂ y)) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Complex.ofReal_mul]; nth_rw 1 [← Complex.conj_ofReal]
    rw [← RCLike.star_def, ofReal_evenBasisFun_zero, ofReal_evenBasisFun_succ]
  have hint : ∀ b : ℤ, IntervalIntegrable
      (fun y ↦ star (fourierBasisFun L 0 y) * fourierBasisFun L b y) volume 0 L := fun b ↦
    (((continuous_fourierBasisFun L 0).star).mul
      (continuous_fourierBasisFun L b)).intervalIntegrable 0 L
  have hpull :
      (∫ y in (0 : ℝ)..L, star (fourierBasisFun L 0 y) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (fourierBasisFun L n₁ y + fourierBasisFun L n₂ y))) =
        (Real.sqrt 2 : ℂ)⁻¹ *
          ((∫ y in (0 : ℝ)..L, star (fourierBasisFun L 0 y) * fourierBasisFun L n₁ y) +
            ∫ y in (0 : ℝ)..L, star (fourierBasisFun L 0 y) * fourierBasisFun L n₂ y) := by
    rw [← intervalIntegral.integral_add (hint n₁) (hint n₂), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hcast, hpull, integral_star_fourierBasisFun_mul hL, integral_star_fourierBasisFun_mul hL,
    ite_eq_right (by dsimp [n₁]; omega), ite_eq_right (by dsimp [n₂]; omega)]; simp

/-- Orthonormality of `{evenBasisFun L N k}_{k : Fin (N + 1)}` in `L²([0, L])` for `0 < L`. -/
theorem integral_evenBasisFun_mul {L : ℝ} (hL : 0 < L) (N : ℕ) (j k : Fin (N + 1)) :
    (∫ y in (0 : ℝ)..L, evenBasisFun L N j y * evenBasisFun L N k y) =
      if j = k then 1 else 0 := by
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · refine Fin.cases ?_ (fun n ↦ ?_) k
    · apply Complex.ofReal_injective
      rw [ite_eq_left rfl, Complex.ofReal_one, ← intervalIntegral.integral_ofReal]
      have hcongr : (∫ y in (0 : ℝ)..L, ((evenBasisFun L N 0 y * evenBasisFun L N 0 y : ℝ) : ℂ)) =
          ∫ y in (0 : ℝ)..L, star (fourierBasisFun L 0 y) * fourierBasisFun L 0 y :=
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [Complex.ofReal_mul]; nth_rw 1 [← Complex.conj_ofReal]
          rw [← RCLike.star_def, ofReal_evenBasisFun_zero]
      rw [hcongr, integral_star_fourierBasisFun_mul hL 0 0, ite_eq_left rfl]
    · rw [integral_evenBasisFun_zero_succ hL N n, ite_eq_right (Fin.succ_ne_zero n).symm]
  · refine Fin.cases ?_ (fun n ↦ ?_) k
    · have hcomm : (∫ y in (0 : ℝ)..L, evenBasisFun L N m.succ y * evenBasisFun L N 0 y) =
          ∫ y in (0 : ℝ)..L, evenBasisFun L N 0 y * evenBasisFun L N m.succ y :=
        intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
      rw [hcomm, integral_evenBasisFun_zero_succ hL N m, ite_eq_right (Fin.succ_ne_zero m)]
    · apply Complex.ofReal_injective
      have hcast :
          ((∫ y in (0 : ℝ)..L, evenBasisFun L N m.succ y * evenBasisFun L N n.succ y : ℝ) : ℂ) =
            ∫ y in (0 : ℝ)..L,
              star (evenBasisFun L N m.succ y : ℂ) * (evenBasisFun L N n.succ y : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun y _ ↦ by
          rw [Complex.ofReal_mul]; nth_rw 1 [← Complex.conj_ofReal]; rw [← RCLike.star_def]
      rw [hcast]
      simp_rw [ofReal_evenBasisFun_succ, RCLike.star_def, map_mul, map_inv₀,
        Complex.conj_ofReal, map_add, ← RCLike.star_def]
      set m₁ : ℤ := (m : ℕ) + 1
      set m₂ : ℤ := -(((m : ℕ) + 1 : ℕ) : ℤ)
      set n₁ : ℤ := (n : ℕ) + 1
      set n₂ : ℤ := -(((n : ℕ) + 1 : ℕ) : ℤ)
      let I (a b : ℤ) : ℂ := ∫ y in (0 : ℝ)..L, star (fourierBasisFun L a y) * fourierBasisFun L b y
      have hint : ∀ a b : ℤ, IntervalIntegrable
          (fun y ↦ star (fourierBasisFun L a y) * fourierBasisFun L b y) volume 0 L := fun a b ↦
        (((continuous_fourierBasisFun L a).star).mul
          (continuous_fourierBasisFun L b)).intervalIntegrable 0 L
      have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
      have hpull :
          (∫ y in (0 : ℝ)..L, ((Real.sqrt 2 : ℂ)⁻¹ *
              (star (fourierBasisFun L m₁ y) + star (fourierBasisFun L m₂ y))) *
              ((Real.sqrt 2 : ℂ)⁻¹ * (fourierBasisFun L n₁ y + fourierBasisFun L n₂ y))) =
            (2 : ℂ)⁻¹ * ((I m₁ n₁ + I m₁ n₂) + (I m₂ n₁ + I m₂ n₂)) := by
        dsimp only [I]
        rw [← intervalIntegral.integral_add (hint m₁ n₁) (hint m₁ n₂),
          ← intervalIntegral.integral_add (hint m₂ n₁) (hint m₂ n₂),
          ← intervalIntegral.integral_add ((hint m₁ n₁).add (hint m₁ n₂))
            ((hint m₂ n₁).add (hint m₂ n₂)), ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [← hc2]; ring
      have h12 : m₁ ≠ n₂ := by dsimp [m₁, n₂]; omega
      have h21 : m₂ ≠ n₁ := by dsimp [m₂, n₁]; omega
      rw [hpull]; dsimp only [I]
      rw [integral_star_fourierBasisFun_mul hL m₁ n₁, integral_star_fourierBasisFun_mul hL m₁ n₂,
        integral_star_fourierBasisFun_mul hL m₂ n₁, integral_star_fourierBasisFun_mul hL m₂ n₂,
        ite_eq_right h12, ite_eq_right h21]
      by_cases hmn : m = n
      · subst hmn; dsimp [m₁, m₂, n₁, n₂]; norm_num
      · have h11 : m₁ ≠ n₁ := by dsimp [m₁, n₁]; intro h; exact hmn (Fin.ext (by omega))
        have h22 : m₂ ≠ n₂ := by dsimp [m₂, n₂]; intro h; exact hmn (Fin.ext (by omega))
        have hsucc : m.succ ≠ n.succ := fun h ↦ hmn (Fin.succ_inj.mp h)
        simp [h11, h22, hsucc]

/-- `L²([0, L])` inner-product preservation for reconstructed even-sector functions (`0 < L`). -/
theorem integral_evenSectorFun_mul {N : ℕ} {L : ℝ} (hL : 0 < L)
    (v w : EuclideanSpace ℝ (Fin (N + 1))) :
    (∫ y in (0 : ℝ)..L, evenSectorFun L v y * evenSectorFun L w y) = ⟪v, w⟫_ℝ := by
  have hexpand : ∀ y : ℝ,
      evenSectorFun L v y * evenSectorFun L w y =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          (v j * w k) * (evenBasisFun L N j y * evenBasisFun L N k y) := fun y ↦ by
    rw [evenSectorFun_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evenSectorFun_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_evenBasisFun_mul hL N j]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _
      exact (continuous_const.mul ((continuous_evenBasisFun L N j).mul
        (continuous_evenBasisFun L N k))).intervalIntegrable 0 L
  · intro j _
    exact (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((continuous_evenBasisFun L N j).mul (continuous_evenBasisFun L N k))).intervalIntegrable 0 L

/-- Parseval isometry `∫_0^L (evenSectorFun L v y)² dy = ‖v‖²` on `[0, L]` for `0 < L`. -/
theorem integral_evenSectorFun_sq {N : ℕ} {L : ℝ} (hL : 0 < L)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    (∫ y in (0 : ℝ)..L, (evenSectorFun L v y) ^ 2) = ‖v‖ ^ 2 := by
  have hsq : (fun y ↦ (evenSectorFun L v y) ^ 2) =
      fun y ↦ evenSectorFun L v y * evenSectorFun L v y := funext fun _ ↦ sq _
  rw [hsq, integral_evenSectorFun_mul hL v v, real_inner_self_eq_norm_sq]

/-! ### 2. Multiplicative profile, `mellin` transform, and exact real zero-set bridge -/

/-- Multiplicative profile `ξ_N(u)` supported on `[λ⁻¹, λ]`, lifted from `evenSectorFun` on
`[0, 2 log λ]` via `y = log u + log λ`. -/
def multiplicativeProfile {N : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (u : ℝ) : ℂ :=
  Set.indicator (Set.Icc lam⁻¹ lam)
    (fun u ↦ (evenSectorFun (2 * Real.log lam) v (Real.log u + Real.log lam) : ℂ)) u

/-- Definitional expansion of `multiplicativeProfile`. -/
theorem multiplicativeProfile_def {N : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (u : ℝ) :
    multiplicativeProfile lam v u = Set.indicator (Set.Icc lam⁻¹ lam)
      (fun u ↦ (evenSectorFun (2 * Real.log lam) v (Real.log u + Real.log lam) : ℂ)) u := by rfl

/-- Evaluation of `multiplicativeProfile` on its support `[λ⁻¹, λ]`. -/
theorem multiplicativeProfile_of_mem {N : ℕ} {lam u : ℝ} (hu : u ∈ Set.Icc lam⁻¹ lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    multiplicativeProfile lam v u =
      (evenSectorFun (2 * Real.log lam) v (Real.log u + Real.log lam) : ℂ) :=
  Set.indicator_of_mem hu _

/-- Evaluation of `multiplicativeProfile` outside `[λ⁻¹, λ]`. -/
theorem multiplicativeProfile_of_notMem {N : ℕ} {lam u : ℝ} (hu : u ∉ Set.Icc lam⁻¹ lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) : multiplicativeProfile lam v u = 0 :=
  Set.indicator_of_notMem hu _

/-- The Connes–Consani–Moscovici Fourier–Mellin transform `ξ̂_N(z) = mellin ξ_N (-i z)`. -/
def fourierMellinTransform {N : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (z : ℂ) : ℂ :=
  mellin (multiplicativeProfile lam v) (-Complex.I * z)

/-- Definitional expansion of `fourierMellinTransform`. -/
theorem fourierMellinTransform_def {N : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (z : ℂ) :
    fourierMellinTransform lam v z = mellin (multiplicativeProfile lam v) (-Complex.I * z) := by rfl

/-- Multiplicative inversion symmetry `ξ_N(u⁻¹) = ξ_N(u)` for `1 < λ` and `0 < u`. -/
theorem multiplicativeProfile_inv {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) {u : ℝ} (hu : 0 < u) :
    multiplicativeProfile lam v u⁻¹ = multiplicativeProfile lam v u := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hL : 2 * Real.log lam ≠ 0 := mul_ne_zero two_ne_zero (Real.log_pos hlam).ne'
  have hmem : u⁻¹ ∈ Set.Icc lam⁻¹ lam ↔ u ∈ Set.Icc lam⁻¹ lam := by
    simp only [Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(inv_le_comm₀ hu hlam0).mp h2, (inv_le_inv₀ hlam0 hu).mp h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(inv_le_inv₀ hlam0 hu).mpr h2, (inv_le_comm₀ hu hlam0).mpr h1⟩⟩
  by_cases hu_mem : u ∈ Set.Icc lam⁻¹ lam
  · rw [multiplicativeProfile_of_mem (hmem.mpr hu_mem), multiplicativeProfile_of_mem hu_mem]
    congr 1
    rw [Real.log_inv, show -Real.log u + Real.log lam =
      2 * Real.log lam - (Real.log u + Real.log lam) by ring]
    exact evenSectorFun_sub_self hL v (Real.log u + Real.log lam)
  · rw [multiplicativeProfile_of_notMem (mt hmem.mp hu_mem), multiplicativeProfile_of_notMem hu_mem]

/-- Because `multiplicativeProfile lam v` is supported on `[λ⁻¹, λ]`, its Mellin transform
converges at every complex exponent `s : ℂ` when `1 < λ`. -/
theorem mellinConvergent_multiplicativeProfile {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (s : ℂ) :
    MellinConvergent (multiplicativeProfile lam v) s := by
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr (zero_lt_one.trans hlam)
  let g : ℝ → ℂ := fun u ↦
    (u : ℂ) ^ (s - 1) * (evenSectorFun (2 * Real.log lam) v (Real.log u + Real.log lam) : ℂ)
  have hg_cont : ContinuousOn g (Set.Icc lam⁻¹ lam) := by
    refine ContinuousOn.mul
      (continuousOn_of_forall_continuousAt fun u hu ↦
        Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr (hlam_inv_pos.trans_le hu.1).ne'))
      (Complex.continuous_ofReal.comp_continuousOn <|
        (continuous_evenSectorFun (2 * Real.log lam) v).comp_continuousOn <|
          (Real.continuousOn_log.mono fun u (hu : u ∈ Set.Icc lam⁻¹ lam) ↦
            (hlam_inv_pos.trans_le hu.1).ne').add continuousOn_const)
  have hg_int : Integrable (Set.indicator (Set.Icc lam⁻¹ lam) g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hg_cont.integrableOn_compact isCompact_Icc)
  have hfun : (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • multiplicativeProfile lam v u) =
      Set.indicator (Set.Icc lam⁻¹ lam) g := by
    ext u; by_cases hu : u ∈ Set.Icc lam⁻¹ lam <;> simp [multiplicativeProfile_def, g, hu]
  rw [MellinConvergent, hfun]; exact hg_int.integrableOn

/-- Explicit multiplicative Haar-measure representation of `fourierMellinTransform` over
`[λ⁻¹, λ]` for `1 < λ`. -/
theorem fourierMellinTransform_eq_setIntegral_Icc {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (z : ℂ) :
    fourierMellinTransform lam v z =
      ∫ u in Set.Icc lam⁻¹ lam,
        multiplicativeProfile lam v u * (u : ℂ) ^ (-Complex.I * z) / (u : ℂ) := by
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr (zero_lt_one.trans hlam)
  rw [fourierMellinTransform_def, mellin]
  let H : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-Complex.I * z - 1) • multiplicativeProfile lam v u
  have hH_ind : H = Set.indicator (Set.Icc lam⁻¹ lam) H := by
    ext u; by_cases hu : u ∈ Set.Icc lam⁻¹ lam <;> simp [H, multiplicativeProfile_def, hu]
  have hsub : Set.Icc lam⁻¹ lam ∩ Set.Ioi 0 = Set.Icc lam⁻¹ lam :=
    Set.inter_eq_left.mpr fun u hu ↦ hlam_inv_pos.trans_le hu.1
  change (∫ u in Set.Ioi 0, H u) = _
  rw [hH_ind, MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hsub]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_inv_pos.trans_le hu.1).ne'
  dsimp [H]; rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one]; ring

/-- The real zero-extraction test function `F_even(γ) = ∫_0^L ξ_N(y) cos(γ (y - L / 2)) dy`. -/
def evenTestFun {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..L, evenSectorFun L v y * Real.cos (γ * (y - L / 2))

/-- Definitional expansion of `evenTestFun`. -/
theorem evenTestFun_def {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    evenTestFun L v γ =
      ∫ y in (0 : ℝ)..L, evenSectorFun L v y * Real.cos (γ * (y - L / 2)) := by rfl

/-- Evenness of `evenTestFun L v` in the spectral parameter `γ`. -/
@[simp, grind =] theorem evenTestFun_neg {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1)))
    (γ : ℝ) : evenTestFun L v (-γ) = evenTestFun L v γ := by
  rw [evenTestFun_def, evenTestFun_def]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    rw [show -γ * (y - L / 2) = -(γ * (y - L / 2)) by ring, Real.cos_neg]

/-- Reflection symmetry `evenSectorFun L v (L - y) = evenSectorFun L v y` forces the centered sine
integral `∫_0^L ξ_N(y) sin(γ (y - L / 2)) dy` to vanish identically. -/
theorem integral_evenSectorFun_mul_sin_centered {N : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    (∫ y in (0 : ℝ)..L, evenSectorFun L v y * Real.sin (γ * (y - L / 2))) = 0 := by
  by_cases hL : L = 0
  · subst hL; simp
  · set f : ℝ → ℝ := fun y ↦ evenSectorFun L v y * Real.sin (γ * (y - L / 2))
    have hcomp : (∫ y in (0 : ℝ)..L, f (L - y)) = ∫ y in (0 : ℝ)..L, f y := by
      have h := intervalIntegral.integral_comp_sub_left f L (a := 0) (b := L)
      rwa [sub_self, sub_zero] at h
    have hodd : ∀ y : ℝ, f (L - y) = -f y := fun y ↦ by
      dsimp [f]
      rw [evenSectorFun_sub_self hL v y,
        show γ * (L - y - L / 2) = -(γ * (y - L / 2)) by ring, Real.sin_neg, mul_neg]
    have hneg : (∫ y in (0 : ℝ)..L, f (L - y)) = -(∫ y in (0 : ℝ)..L, f y) := by
      simp_rw [hodd, intervalIntegral.integral_neg]
    linarith

/-- Centered complex exponential integral identity on `[0, L]`: for real `γ`, the imaginary sine
part vanishes by reflection symmetry, leaving `(evenTestFun L v γ : ℂ)`. -/
theorem integral_evenSectorFun_mul_cexp_centered {N : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    (∫ y in (0 : ℝ)..L,
        (evenSectorFun L v y : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (y - L / 2))) =
      (evenTestFun L v γ : ℂ) := by
  have hexp : ∀ y : ℝ,
      (evenSectorFun L v y : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (y - L / 2)) =
        ((evenSectorFun L v y * Real.cos (γ * (y - L / 2)) : ℝ) : ℂ) -
          Complex.I * ((evenSectorFun L v y * Real.sin (γ * (y - L / 2)) : ℝ) : ℂ) := fun y ↦ by
    set θ : ℝ := γ * (y - L / 2)
    have harg : (-Complex.I * (γ : ℂ) * ((y : ℂ) - (L : ℂ) / 2) : ℂ) = (-(θ : ℂ)) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hc1 : IntervalIntegrable
      (fun y : ℝ ↦ ((evenSectorFun L v y * Real.cos (γ * (y - L / 2)) : ℝ) : ℂ)) volume 0 L :=
    (Complex.continuous_ofReal.comp ((continuous_evenSectorFun L v).mul
      (by fun_prop))).intervalIntegrable 0 L
  have hc2 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.I * ((evenSectorFun L v y * Real.sin (γ * (y - L / 2)) : ℝ) : ℂ))
      volume 0 L :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_evenSectorFun L v).mul
      (by fun_prop)))).intervalIntegrable 0 L
  simp_rw [hexp]
  rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_evenSectorFun_mul_sin_centered, Complex.ofReal_zero, mul_zero, sub_zero,
    evenTestFun_def]

/-- Change of variables `u = exp(y - log λ)` (`y ∈ [0, 2 log λ]`) expressing
`fourierMellinTransform lam v z` for any `z : ℂ` as a centered additive Fourier–Laplace integral.
-/
theorem fourierMellinTransform_eq_centered_integral {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (z : ℂ) :
    fourierMellinTransform lam v z = ∫ y in (0 : ℝ)..(2 * Real.log lam),
      (evenSectorFun (2 * Real.log lam) v y : ℂ) *
        Complex.exp (-Complex.I * z * (y - Real.log lam)) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  set L : ℝ := 2 * Real.log lam
  have hL : 0 < L := by dsimp [L]; positivity
  let φ : ℝ → ℝ := fun y ↦ Real.exp (y - Real.log lam)
  have hφ_deriv : ∀ y ∈ Set.Ioc 0 L, HasDerivWithinAt φ (φ y) (Set.Ioc 0 L) y := fun y _ ↦ by
    have hd : HasDerivAt φ (Real.exp (y - Real.log lam) * 1) y :=
      ((hasDerivAt_id' y).sub_const (Real.log lam)).exp
    rw [mul_one] at hd; exact hd.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioc 0 L) := fun _ _ _ _ h ↦
    sub_left_injective (Real.exp_injective h)
  have hφ_img : φ '' Set.Ioc 0 L = Set.Ioc lam⁻¹ lam := by
    ext u; simp only [Set.mem_image, Set.mem_Ioc, φ]
    refine ⟨fun ⟨y, ⟨hy0, hyL⟩, hyeq⟩ ↦ hyeq ▸
        ⟨by rw [← Real.exp_log hlam0, ← Real.exp_neg, Real.exp_lt_exp, Real.log_exp]; linarith,
         by rw [← Real.exp_log hlam0, Real.exp_le_exp, Real.log_exp]; dsimp [L] at hyL; linarith⟩,
      fun ⟨hu_lo, hu_hi⟩ ↦ ?_⟩
    have hu0 : 0 < u := (inv_pos.mpr hlam0).trans hu_lo
    refine ⟨Real.log u + Real.log lam, ⟨?_, ?_⟩, by rw [add_sub_cancel_right, Real.exp_log hu0]⟩
    · have hlt := Real.log_lt_log (inv_pos.mpr hlam0) hu_lo; rw [Real.log_inv] at hlt; linarith
    · have hle := Real.log_le_log hu0 hu_hi; dsimp [L]; linarith
  rw [fourierMellinTransform_eq_setIntegral_Icc hlam v z,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hφ_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hφ_deriv hφ_inj,
    intervalIntegral.integral_of_le hL.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  have hy_mem : φ y ∈ Set.Icc lam⁻¹ lam :=
    Set.Ioc_subset_Icc_self (hφ_img ▸ Set.mem_image_of_mem φ hy)
  have hφ_pos : 0 < φ y := Real.exp_pos _
  have hcpow : ((φ y : ℂ) ^ (-Complex.I * z)) =
      Complex.exp (-Complex.I * z * (y - Real.log lam)) := by
    dsimp [φ]
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_nonneg])]
    congr 1; push_cast; ring
  rw [abs_of_pos hφ_pos, Complex.real_smul, multiplicativeProfile_of_mem hy_mem, hcpow,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hφ_pos.ne')]
  dsimp [φ, L]; rw [Real.log_exp, sub_add_cancel]

/-- Exact real-line identification: for `1 < λ` and real spectral parameter `γ : ℝ`,
`fourierMellinTransform lam v γ` equals `(evenTestFun (2 * log λ) v γ : ℂ)`. -/
theorem fourierMellinTransform_ofReal {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    fourierMellinTransform lam v (γ : ℂ) = (evenTestFun (2 * Real.log lam) v γ : ℂ) := by
  rw [fourierMellinTransform_eq_centered_integral hlam v (γ : ℂ),
    ← integral_evenSectorFun_mul_cexp_centered (2 * Real.log lam) v γ]
  exact intervalIntegral.integral_congr fun y _ ↦ by congr 2; push_cast; ring

/-- Real zero-set equality between `fourierMellinTransform lam v` and `evenTestFun (2 * log λ) v`
for `1 < λ`. -/
@[simp, grind =] theorem fourierMellinTransform_ofReal_eq_zero_iff {N : ℕ} {lam : ℝ}
    (hlam : 1 < lam) (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    fourierMellinTransform lam v (γ : ℂ) = 0 ↔ evenTestFun (2 * Real.log lam) v γ = 0 := by
  rw [fourierMellinTransform_ofReal hlam v γ, Complex.ofReal_eq_zero]

/-- Uncentered additive Fourier integral on `[0, L]` (`u = e^y` on `[1, c]`, `L = log c`). -/
theorem integral_evenSectorFun_mul_cexp_uncentered {N : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    (∫ y in (0 : ℝ)..L, (evenSectorFun L v y : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * y)) =
      Complex.exp (-Complex.I * (γ : ℂ) * (L / 2)) * (evenTestFun L v γ : ℂ) := by
  rw [← integral_evenSectorFun_mul_cexp_centered L v γ, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

/-- The uncentered Fourier integral on `[0, L]` has the exact same real zero set as
`evenTestFun L v`. -/
theorem integral_evenSectorFun_mul_cexp_uncentered_eq_zero_iff {N : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    (∫ y in (0 : ℝ)..L, (evenSectorFun L v y : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * y)) = 0 ↔
      evenTestFun L v γ = 0 := by
  rw [integral_evenSectorFun_mul_cexp_uncentered, mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _), Complex.ofReal_eq_zero]

/-- Multiplicative change of variables `u = e^y` on `[1, c]` (`1 < c`, `L = log c`), relating the
uncentered `[1, c]` Mellin integral to `evenTestFun (Real.log c) v γ`. -/
theorem setIntegral_Icc_one_uncentered {N : ℕ} {c : ℝ} (hc : 1 < c)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    (∫ u in Set.Icc 1 c, (evenSectorFun (Real.log c) v (Real.log u) : ℂ) *
        (u : ℂ) ^ (-Complex.I * (γ : ℂ)) / (u : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ) * (Real.log c / 2)) *
        (evenTestFun (Real.log c) v γ : ℂ) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set L : ℝ := Real.log c
  have hL : 0 < L := Real.log_pos hc
  have hexp_deriv : ∀ y ∈ Set.Ioc 0 L, HasDerivWithinAt Real.exp (Real.exp y) (Set.Ioc 0 L) y :=
    fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt
  have hexp_img : Real.exp '' Set.Ioc 0 L = Set.Ioc 1 c := by
    ext u; simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨fun ⟨y, ⟨hy0, hyL⟩, hyeq⟩ ↦ hyeq ▸ ⟨Real.one_lt_exp_iff.mpr hy0,
        by rw [← Real.exp_log hc0]; exact Real.exp_le_exp.mpr hyL⟩,
      fun ⟨hu1, huc⟩ ↦ ?_⟩
    have hu0 : 0 < u := zero_lt_one.trans hu1
    exact ⟨Real.log u, ⟨Real.log_pos hu1, Real.log_le_log hu0 huc⟩, Real.exp_log hu0⟩
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hexp_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hexp_deriv
      Real.exp_injective.injOn,
    ← integral_evenSectorFun_mul_cexp_uncentered L v γ, intervalIntegral.integral_of_le hL.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hcpow : ((Real.exp y : ℂ) ^ (-Complex.I * (γ : ℂ))) =
      Complex.exp (-Complex.I * (γ : ℂ) * y) := by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_nonneg])]; congr 1; ring
  rw [abs_of_pos hexp_pos, Complex.real_smul, Real.log_exp, hcpow,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hexp_pos.ne')]

/-! ### 3. Quantitative multi-zero perturbation and implicit sensitivity theory -/

/-- The `(N + 1)`-dimensional Fourier–Mellin basis vector `φ(γ)` with `k`-th coordinate
`∫_0^L e_k(y) cos(γ (y - L / 2)) dy`. -/
def fourierMellinBasisVec (L : ℝ) (N : ℕ) (γ : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k : Fin (N + 1) ↦
    ∫ y in (0 : ℝ)..L, evenBasisFun L N k y * Real.cos (γ * (y - L / 2))

/-- Definitional expansion of `fourierMellinBasisVec`. -/
theorem fourierMellinBasisVec_def (L : ℝ) (N : ℕ) (γ : ℝ) :
    fourierMellinBasisVec L N γ = WithLp.toLp 2 fun k : Fin (N + 1) ↦
      ∫ y in (0 : ℝ)..L, evenBasisFun L N k y * Real.cos (γ * (y - L / 2)) := by rfl

/-- Coordinate evaluation of `fourierMellinBasisVec`. -/
@[simp, grind =] theorem fourierMellinBasisVec_apply (L : ℝ) (N : ℕ) (γ : ℝ) (k : Fin (N + 1)) :
    fourierMellinBasisVec L N γ k =
      ∫ y in (0 : ℝ)..L, evenBasisFun L N k y * Real.cos (γ * (y - L / 2)) := by rfl

/-- The `(N + 1)`-dimensional Fourier–Mellin derivative vector `φ'(γ)` with `k`-th coordinate
`∫_0^L -(y - L / 2) e_k(y) sin(γ (y - L / 2)) dy`. -/
def fourierMellinDerivVec (L : ℝ) (N : ℕ) (γ : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k : Fin (N + 1) ↦
    ∫ y in (0 : ℝ)..L, -(y - L / 2) * evenBasisFun L N k y * Real.sin (γ * (y - L / 2))

/-- Definitional expansion of `fourierMellinDerivVec`. -/
theorem fourierMellinDerivVec_def (L : ℝ) (N : ℕ) (γ : ℝ) :
    fourierMellinDerivVec L N γ = WithLp.toLp 2 fun k : Fin (N + 1) ↦
      ∫ y in (0 : ℝ)..L,
        -(y - L / 2) * evenBasisFun L N k y * Real.sin (γ * (y - L / 2)) := by rfl

/-- Coordinate evaluation of `fourierMellinDerivVec`. -/
@[simp, grind =] theorem fourierMellinDerivVec_apply (L : ℝ) (N : ℕ) (γ : ℝ) (k : Fin (N + 1)) :
    fourierMellinDerivVec L N γ k =
      ∫ y in (0 : ℝ)..L,
        -(y - L / 2) * evenBasisFun L N k y * Real.sin (γ * (y - L / 2)) := by rfl

/-- Exact Euclidean inner-product representation `evenTestFun L v γ = ⟪v, φ(γ)⟫_ℝ`. -/
theorem evenTestFun_eq_inner {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    evenTestFun L v γ = ⟪v, fourierMellinBasisVec L N γ⟫_ℝ := by
  rw [evenTestFun_def]
  have hexpand :
      (fun y ↦ evenSectorFun L v y * Real.cos (γ * (y - L / 2))) =
        fun y ↦ ∑ k : Fin (N + 1), v k * (evenBasisFun L N k y * Real.cos (γ * (y - L / 2))) := by
    ext y; simp only [evenSectorFun_def, Finset.sum_mul, mul_assoc]
  rw [hexpand, intervalIntegral.integral_finsetSum]
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← fourierMellinBasisVec_apply]; simp [mul_comm]
  · intro k _
    exact (continuous_const.mul ((continuous_evenBasisFun L N k).mul
      (by fun_prop))).intervalIntegrable 0 L

/-- Sharp `v`-Lipschitz bound `|F_even(γ; v) - F_even(γ; w)| ≤ ‖v - w‖ * ‖φ(γ)‖`. -/
theorem abs_evenTestFun_sub_le {N : ℕ} (L : ℝ) (v w : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    |evenTestFun L v γ - evenTestFun L w γ| ≤ ‖v - w‖ * ‖fourierMellinBasisVec L N γ‖ := by
  rw [evenTestFun_eq_inner L v γ, evenTestFun_eq_inner L w γ, ← inner_sub_left]
  exact abs_real_inner_le_norm (v - w) (fourierMellinBasisVec L N γ)

/-- Sharp attainment of the `v`-Lipschitz constant along the sensitivity direction
`v - w = c • φ(γ)` (`0 ≤ c`). -/
theorem abs_evenTestFun_sub_eq_of_sub_eq_smul {N : ℕ} (L : ℝ)
    {v w : EuclideanSpace ℝ (Fin (N + 1))} {c : ℝ} (hc : 0 ≤ c) (γ : ℝ)
    (hvw : v - w = c • fourierMellinBasisVec L N γ) :
    |evenTestFun L v γ - evenTestFun L w γ| = ‖v - w‖ * ‖fourierMellinBasisVec L N γ‖ := by
  rw [evenTestFun_eq_inner L v γ, evenTestFun_eq_inner L w γ, ← inner_sub_left, hvw,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hc,
    abs_of_nonneg (by positivity), sq, mul_assoc]

private lemma euclidean_eq_sum_single {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) :
    x = ∑ k : Fin (N + 1), x k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinatewise `γ`-derivative of `fourierMellinBasisVec` under the integral sign for `0 < L`. -/
theorem hasDerivAt_fourierMellinBasisVec_apply {L : ℝ} (hL : 0 < L) (N : ℕ) (k : Fin (N + 1))
    (γ : ℝ) :
    HasDerivAt (fun γ' ↦ fourierMellinBasisVec L N γ' k) (fourierMellinDerivVec L N γ k) γ := by
  let F : ℝ → ℝ → ℝ := fun u y ↦ evenBasisFun L N k y * Real.cos (u * (y - L / 2))
  let F' : ℝ → ℝ → ℝ := fun u y ↦
    -(y - L / 2) * evenBasisFun L N k y * Real.sin (u * (y - L / 2))
  let bound : ℝ → ℝ := fun y ↦ L * |evenBasisFun L N k y|
  have hF_meas : ∀ᶠ u in 𝓝 γ, AEStronglyMeasurable (F u) (volume.restrict (Ι (0 : ℝ) L)) :=
    Eventually.of_forall fun u ↦ Continuous.aestronglyMeasurable
      ((continuous_evenBasisFun L N k).mul (by fun_prop))
  have hF_int : IntervalIntegrable (F γ) volume 0 L :=
    ((continuous_evenBasisFun L N k).mul (by fun_prop)).intervalIntegrable 0 L
  have hF'_meas : AEStronglyMeasurable (F' γ) (volume.restrict (Ι (0 : ℝ) L)) :=
    Continuous.aestronglyMeasurable (((by fun_prop : Continuous fun y : ℝ ↦ -(y - L / 2)).mul
      (continuous_evenBasisFun L N k)).mul (by fun_prop))
  have h_bound : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) L → ∀ u ∈ (univ : Set ℝ), ‖F' u y‖ ≤ bound y := by
    refine Eventually.of_forall fun y hy u _ ↦ ?_
    rw [uIoc_of_le hL.le] at hy
    have hy_abs : |-(y - L / 2)| ≤ L := by
      rw [abs_neg, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsin : |Real.sin (u * (y - L / 2))| ≤ 1 := Real.abs_sin_le_one _
    change |-(y - L / 2) * evenBasisFun L N k y * Real.sin (u * (y - L / 2))| ≤ _
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hy_abs (abs_nonneg _)) hsin (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hbound_int : IntervalIntegrable bound volume 0 L :=
    (continuous_const.mul (continuous_evenBasisFun L N k).abs).intervalIntegrable 0 L
  have h_diff : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) L → ∀ u ∈ (univ : Set ℝ),
      HasDerivAt (fun v ↦ F v y) (F' u y) u := Eventually.of_forall fun y _ u _ ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ v * (y - L / 2)) (y - L / 2) u := by
      simpa using (hasDerivAt_id u).mul_const (y - L / 2)
    convert hlin.cos.const_mul (evenBasisFun L N k y) using 1; dsimp [F']; ring
  simpa only [fourierMellinBasisVec_apply, fourierMellinDerivVec_apply] using
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Vector-valued `γ`-differentiability of `fourierMellinBasisVec L N` for `0 < L`. -/
theorem hasDerivAt_fourierMellinBasisVec {L : ℝ} (hL : 0 < L) (N : ℕ) (γ : ℝ) :
    HasDerivAt (fourierMellinBasisVec L N) (fourierMellinDerivVec L N γ) γ := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_fourierMellinBasisVec_apply hL N k γ).smul_const (EuclideanSpace.single k (1 : ℝ))
  simpa only [← euclidean_eq_sum_single] using hsum

/-- Continuity of `fourierMellinDerivVec L N` in `γ`. -/
theorem continuous_fourierMellinDerivVec (L : ℝ) (N : ℕ) :
    Continuous (fourierMellinDerivVec L N) := by
  rw [show fourierMellinDerivVec L N = fun γ ↦
      ∑ k : Fin (N + 1), fourierMellinDerivVec L N γ k • EuclideanSpace.single k (1 : ℝ) from
    funext fun γ ↦ euclidean_eq_sum_single (fourierMellinDerivVec L N γ)]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  let G : ℝ → ℝ → ℝ := fun γ y ↦ -(y - L / 2) * evenBasisFun L N k y * Real.sin (γ * (y - L / 2))
  have hG : Continuous G.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦
      -(p.2 - L / 2) * evenBasisFun L N k p.2 * Real.sin (p.1 * (p.2 - L / 2))
    exact Continuous.mul (Continuous.mul (by fun_prop)
      ((continuous_evenBasisFun L N k).comp continuous_snd)) (by fun_prop)
  have hcoord : Continuous fun γ ↦ fourierMellinDerivVec L N γ k := by
    simpa only [fourierMellinDerivVec_apply] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_const
  exact hcoord.smul continuous_const

/-- Strict `γ`-differentiability of `fourierMellinBasisVec L N` for `0 < L`. -/
theorem hasStrictDerivAt_fourierMellinBasisVec {L : ℝ} (hL : 0 < L) (N : ℕ) (γ : ℝ) :
    HasStrictDerivAt (fourierMellinBasisVec L N) (fourierMellinDerivVec L N γ) γ :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Eventually.of_forall (hasDerivAt_fourierMellinBasisVec hL N))
    (continuous_fourierMellinDerivVec L N).continuousAt

/-- Exact `γ`-differentiability of `evenTestFun L v`: for `0 < L`,
`HasDerivAt (evenTestFun L v) ⟪v, fourierMellinDerivVec L N γ⟫_ℝ γ`. -/
theorem hasDerivAt_evenTestFun {N : ℕ} {L : ℝ} (hL : 0 < L)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    HasDerivAt (evenTestFun L v) ⟪v, fourierMellinDerivVec L N γ⟫_ℝ γ := by
  rw [show evenTestFun L v = fun γ' ↦ ⟪v, fourierMellinBasisVec L N γ'⟫_ℝ from
    funext (evenTestFun_eq_inner L v)]
  simpa using (hasDerivAt_const γ v).inner ℝ (hasDerivAt_fourierMellinBasisVec hL N γ)

/-- Formula for `deriv (evenTestFun L v) γ` as the Euclidean inner product
`⟪v, fourierMellinDerivVec L N γ⟫_ℝ` (`0 < L`). -/
theorem deriv_evenTestFun {N : ℕ} {L : ℝ} (hL : 0 < L)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    deriv (evenTestFun L v) γ = ⟪v, fourierMellinDerivVec L N γ⟫_ℝ :=
  (hasDerivAt_evenTestFun hL v γ).deriv

/-- Joint strict Fréchet differentiability of `(v, γ) ↦ evenTestFun L v γ` on
`EuclideanSpace ℝ (Fin (N + 1)) × ℝ` for `0 < L`. -/
theorem hasStrictFDerivAt_evenTestFun_prod {N : ℕ} {L : ℝ} (hL : 0 < L)
    (v₀ : EuclideanSpace ℝ (Fin (N + 1))) (γ₀ : ℝ) :
    HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin (N + 1)) × ℝ ↦ evenTestFun L p.1 p.2)
      ((innerSL ℝ (fourierMellinBasisVec L N γ₀)).coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (evenTestFun L v₀) γ₀)))
      (v₀, γ₀) := by
  let V := EuclideanSpace ℝ (Fin (N + 1))
  have hsnd := (hasStrictDerivAt_fourierMellinBasisVec hL N γ₀).hasStrictFDerivAt.comp (v₀, γ₀)
    (ContinuousLinearMap.snd ℝ V ℝ).hasStrictFDerivAt
  have hinner := (ContinuousLinearMap.fst ℝ V ℝ).hasStrictFDerivAt.inner ℝ hsnd
  have heq_fun : (fun p : V × ℝ ↦ ⟪p.1, fourierMellinBasisVec L N p.2⟫_ℝ) =
      fun p : V × ℝ ↦ evenTestFun L p.1 p.2 :=
    funext fun p ↦ (evenTestFun_eq_inner L p.1 p.2).symm
  have hclm :
      (fderivInnerCLM ℝ (v₀, fourierMellinBasisVec L N γ₀)).comp
          ((ContinuousLinearMap.fst ℝ V ℝ).prod
            ((ContinuousLinearMap.toSpanSingleton ℝ (fourierMellinDerivVec L N γ₀)).comp
              (ContinuousLinearMap.snd ℝ V ℝ))) =
        (innerSL ℝ (fourierMellinBasisVec L N γ₀)).coprod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (evenTestFun L v₀) γ₀)) := by
    refine DFunLike.ext _ _ fun ⟨δv, δγ⟩ ↦ ?_
    change (fderivInnerCLM ℝ (v₀, fourierMellinBasisVec L N γ₀))
        (δv, δγ • fourierMellinDerivVec L N γ₀) =
      ⟪fourierMellinBasisVec L N γ₀, δv⟫_ℝ + δγ * deriv (evenTestFun L v₀) γ₀
    rw [fderivInnerCLM_apply]; dsimp only
    rw [real_inner_smul_right, real_inner_comm δv, deriv_evenTestFun hL v₀ γ₀, add_comm]
  change HasStrictFDerivAt (fun p : V × ℝ ↦ ⟪p.1, fourierMellinBasisVec L N p.2⟫_ℝ)
      ((fderivInnerCLM ℝ (v₀, fourierMellinBasisVec L N γ₀)).comp
        ((ContinuousLinearMap.fst ℝ V ℝ).prod
          ((ContinuousLinearMap.toSpanSingleton ℝ (fourierMellinDerivVec L N γ₀)).comp
            (ContinuousLinearMap.snd ℝ V ℝ)))) (v₀, γ₀) at hinner
  rwa [heq_fun, hclm] at hinner

/-- Continuous linear functional `δv ↦ -⟪δv, φ(γ₀)⟫_ℝ / deriv (evenTestFun L v₀) γ₀` giving the
Fréchet derivative of `implicitZeroMap` at `(v₀, γ₀)`. -/
def implicitZeroSensitivityCLM {N : ℕ} (L : ℝ) (v₀ : EuclideanSpace ℝ (Fin (N + 1))) (γ₀ : ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
  (-(deriv (evenTestFun L v₀) γ₀)⁻¹) • innerSL ℝ (fourierMellinBasisVec L N γ₀)

/-- Definitional expansion of `implicitZeroSensitivityCLM`. -/
theorem implicitZeroSensitivityCLM_def {N : ℕ} (L : ℝ) (v₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (γ₀ : ℝ) : implicitZeroSensitivityCLM L v₀ γ₀ =
      (-(deriv (evenTestFun L v₀) γ₀)⁻¹) • innerSL ℝ (fourierMellinBasisVec L N γ₀) := by rfl

/-- Evaluation of `implicitZeroSensitivityCLM` on a perturbation vector `δv`. -/
@[simp, grind =]
theorem implicitZeroSensitivityCLM_apply {N : ℕ} (L : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin (N + 1))) (γ₀ : ℝ) (δv : EuclideanSpace ℝ (Fin (N + 1))) :
    implicitZeroSensitivityCLM L v₀ γ₀ δv =
      -⟪δv, fourierMellinBasisVec L N γ₀⟫_ℝ / deriv (evenTestFun L v₀) γ₀ := by
  rw [implicitZeroSensitivityCLM_def, smul_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul]
  ring

/-- Operator norm of `implicitZeroSensitivityCLM`:
`‖implicitZeroSensitivityCLM L v₀ γ₀‖ = ‖φ(γ₀)‖ / |deriv (evenTestFun L v₀) γ₀|`. -/
theorem norm_implicitZeroSensitivityCLM {N : ℕ} (L : ℝ) (v₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (γ₀ : ℝ) : ‖implicitZeroSensitivityCLM L v₀ γ₀‖ =
      ‖fourierMellinBasisVec L N γ₀‖ / |deriv (evenTestFun L v₀) γ₀| := by
  rw [implicitZeroSensitivityCLM_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
    innerSL_apply_norm, inv_mul_eq_div]

private def implicitZeroData {N : ℕ} {L : ℝ} (hL : 0 < L) (v₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (γ₀ : ℝ) (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    ImplicitFunctionData ℝ (EuclideanSpace ℝ (Fin (N + 1)) × ℝ) ℝ
      (EuclideanSpace ℝ (Fin (N + 1))) where
  leftFun p := evenTestFun L p.1 p.2
  leftDeriv := (innerSL ℝ (fourierMellinBasisVec L N γ₀)).coprod
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (evenTestFun L v₀) γ₀))
  rightFun := Prod.fst
  rightDeriv := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (N + 1))) ℝ
  pt := (v₀, γ₀)
  hasStrictFDerivAt_leftFun := hasStrictFDerivAt_evenTestFun_prod hL v₀ γ₀
  hasStrictFDerivAt_rightFun :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (N + 1))) ℝ).hasStrictFDerivAt
  range_leftDeriv := LinearMap.range_eq_top.mpr fun r ↦ ⟨(0, r / deriv (evenTestFun L v₀) γ₀), by
    change ⟪fourierMellinBasisVec L N γ₀, (0 : EuclideanSpace ℝ (Fin (N + 1)))⟫_ℝ +
      (r / deriv (evenTestFun L v₀) γ₀) * deriv (evenTestFun L v₀) γ₀ = r
    rw [inner_zero_right, zero_add, div_mul_cancel₀ _ hderiv]⟩
  range_rightDeriv := LinearMap.range_eq_top.mpr fun v ↦ ⟨(v, 0), rfl⟩
  isCompl_ker := by
    refine IsCompl.of_eq ?_ ?_
    · rw [Submodule.eq_bot_iff]; rintro ⟨δv, δγ⟩ ⟨hf0, hg0⟩
      change δv = 0 at hg0; subst hg0
      change ⟪fourierMellinBasisVec L N γ₀, (0 : EuclideanSpace ℝ (Fin (N + 1)))⟫_ℝ +
        δγ * deriv (evenTestFun L v₀) γ₀ = 0 at hf0
      rw [inner_zero_right, zero_add, mul_eq_zero] at hf0
      exact Prod.ext rfl (hf0.resolve_right hderiv)
    · rw [Submodule.eq_top_iff']; rintro ⟨δv, δγ⟩
      set t : ℝ := implicitZeroSensitivityCLM L v₀ γ₀ δv
      have hmem1 : (δv, t) ∈ LinearMap.ker
          (((innerSL ℝ (fourierMellinBasisVec L N γ₀)).coprod
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (deriv (evenTestFun L v₀) γ₀))).toLinearMap) := by
        change ⟪fourierMellinBasisVec L N γ₀, δv⟫_ℝ + t * deriv (evenTestFun L v₀) γ₀ = 0
        rw [real_inner_comm]; dsimp [t]
        rw [implicitZeroSensitivityCLM_apply, div_mul_cancel₀ _ hderiv]; ring
      have hmem2 : ((0 : EuclideanSpace ℝ (Fin (N + 1))), δγ - t) ∈ LinearMap.ker
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (N + 1))) ℝ).toLinearMap) := rfl
      have hsum : (δv, t) + ((0 : EuclideanSpace ℝ (Fin (N + 1))), δγ - t) = (δv, δγ) := by
        ext <;> simp
      exact hsum ▸ Submodule.add_mem_sup hmem1 hmem2

/-- Local implicit level-set / zero-branch map `v ↦ γ(v)` around `(v₀, γ₀)` when
`deriv (evenTestFun L v₀) γ₀ ≠ 0` (`0 < L`), constructed via `ImplicitFunctionData`. -/
def implicitZeroMap {N : ℕ} {L : ℝ} (hL : 0 < L) {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ}
    (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) (v : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  ((implicitZeroData hL v₀ γ₀ hderiv).implicitFunction (evenTestFun L v₀ γ₀) v).2

/-- At the base vector `v₀`, `implicitZeroMap hL hderiv v₀ = γ₀`. -/
@[simp, grind =]
theorem implicitZeroMap_self {N : ℕ} {L : ℝ} (hL : 0 < L) {v₀ : EuclideanSpace ℝ (Fin (N + 1))}
    {γ₀ : ℝ} (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) : implicitZeroMap hL hderiv v₀ = γ₀ :=
  congrArg Prod.snd (implicitZeroData hL v₀ γ₀ hderiv).implicitFunction_apply_image.self_of_nhds

/-- Local level-set identity `evenTestFun L v (implicitZeroMap hL hderiv v) = evenTestFun L v₀ γ₀`
for `v` in a neighborhood of `v₀`. -/
theorem eventually_evenTestFun_implicitZeroMap_eq {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ} (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    ∀ᶠ v in 𝓝 v₀, evenTestFun L v (implicitZeroMap hL hderiv v) = evenTestFun L v₀ γ₀ := by
  let data := implicitZeroData hL v₀ γ₀ hderiv
  have hprod := data.prodFun_implicitFunction
  rw [data.prodFun_apply] at hprod
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ (data.leftFun data.pt, v) :=
    continuous_const.prodMk continuous_id
  refine (hcont.continuousAt.eventually hprod).mono fun v hv ↦ ?_
  rw [data.prodFun_apply] at hv
  have hv1 : (data.implicitFunction (evenTestFun L v₀ γ₀) v).1 = v := congrArg Prod.snd hv
  have hv2 : evenTestFun L (data.implicitFunction (evenTestFun L v₀ γ₀) v).1
      (implicitZeroMap hL hderiv v) = evenTestFun L v₀ γ₀ := congrArg Prod.fst hv
  rwa [hv1] at hv2

/-- Local zero-tracking property: if `evenTestFun L v₀ γ₀ = 0` and
`deriv (evenTestFun L v₀) γ₀ ≠ 0` (`0 < L`), then `evenTestFun L v (implicitZeroMap hL hderiv v)`
vanishes for all `v` sufficiently close to `v₀`. -/
theorem eventually_evenTestFun_implicitZeroMap_eq_zero {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ}
    (hzero : evenTestFun L v₀ γ₀ = 0) (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    ∀ᶠ v in 𝓝 v₀, evenTestFun L v (implicitZeroMap hL hderiv v) = 0 :=
  (eventually_evenTestFun_implicitZeroMap_eq hL hderiv).mono fun _ hv ↦ hv.trans hzero

/-- Local uniqueness of the implicit zero branch: near `(v₀, γ₀)` with `evenTestFun L v₀ γ₀ = 0`
and `deriv (evenTestFun L v₀) γ₀ ≠ 0` (`0 < L`), `evenTestFun L p.1 p.2 = 0` if and only if
`implicitZeroMap hL hderiv p.1 = p.2`. -/
theorem eventually_evenTestFun_eq_zero_iff {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ}
    (hzero : evenTestFun L v₀ γ₀ = 0) (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin (N + 1)) × ℝ in 𝓝 (v₀, γ₀),
      evenTestFun L p.1 p.2 = 0 ↔ implicitZeroMap hL hderiv p.1 = p.2 := by
  let data := implicitZeroData hL v₀ γ₀ hderiv
  filter_upwards [data.leftFun_eq_iff_implicitFunction,
    data.rightFun_implicitFunction_eq_rightFun] with p hp₁ hp₂
  change evenTestFun L p.1 p.2 = evenTestFun L v₀ γ₀ ↔
    data.implicitFunction (evenTestFun L v₀ γ₀) p.1 = p at hp₁
  change (data.implicitFunction (evenTestFun L v₀ γ₀) p.1).1 = p.1 at hp₂
  rw [← hzero, hp₁, Prod.ext_iff, hp₂]; simp [implicitZeroMap, data]

/-- Strict Fréchet differentiability of `implicitZeroMap hL hderiv` at `v₀` with derivative
`implicitZeroSensitivityCLM L v₀ γ₀`. -/
theorem hasStrictFDerivAt_implicitZeroMap {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ} (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    HasStrictFDerivAt (implicitZeroMap hL hderiv) (implicitZeroSensitivityCLM L v₀ γ₀) v₀ := by
  let V := EuclideanSpace ℝ (Fin (N + 1))
  let data := implicitZeroData hL v₀ γ₀ hderiv
  let g'inv : V →L[ℝ] V × ℝ :=
    (ContinuousLinearMap.id ℝ V).prod (implicitZeroSensitivityCLM L v₀ γ₀)
  have hg'inv_r : data.rightDeriv.comp g'inv = ContinuousLinearMap.id ℝ V := by ext v; rfl
  have hg'inv_l : data.leftDeriv.comp g'inv = 0 := by
    ext v
    change ⟪fourierMellinBasisVec L N γ₀, v⟫_ℝ +
      implicitZeroSensitivityCLM L v₀ γ₀ v * deriv (evenTestFun L v₀) γ₀ = 0
    rw [real_inner_comm, implicitZeroSensitivityCLM_apply, div_mul_cancel₀ _ hderiv]; ring
  have hcomp := (ContinuousLinearMap.snd ℝ V ℝ).hasStrictFDerivAt.comp v₀
    (data.hasStrictFDerivAt_implicitFunction g'inv hg'inv_r hg'inv_l)
  have hclm : (ContinuousLinearMap.snd ℝ V ℝ).comp g'inv = implicitZeroSensitivityCLM L v₀ γ₀ := by
    ext v; rfl
  rwa [hclm] at hcomp

/-- Fréchet differentiability of `implicitZeroMap hL hderiv` at `v₀`. -/
theorem hasFDerivAt_implicitZeroMap {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ} (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    HasFDerivAt (implicitZeroMap hL hderiv) (implicitZeroSensitivityCLM L v₀ γ₀) v₀ :=
  (hasStrictFDerivAt_implicitZeroMap hL hderiv).hasFDerivAt

/-- Exact formula for `fderiv ℝ (implicitZeroMap hL hderiv) v₀`. -/
@[simp, grind =]
theorem fderiv_implicitZeroMap {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ} (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    fderiv ℝ (implicitZeroMap hL hderiv) v₀ = implicitZeroSensitivityCLM L v₀ γ₀ :=
  (hasFDerivAt_implicitZeroMap hL hderiv).fderiv

/-- Implicit zero-sensitivity directional derivative formula at a simple zero `(v₀, γ₀)`. -/
theorem implicitZeroSensitivity_apply {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ}
    (hzero : evenTestFun L v₀ γ₀ = 0) (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0)
    (δv : EuclideanSpace ℝ (Fin (N + 1))) :
    (∀ᶠ v in 𝓝 v₀, evenTestFun L v (implicitZeroMap hL hderiv v) = 0) ∧
      fderiv ℝ (implicitZeroMap hL hderiv) v₀ δv =
        -⟪δv, fourierMellinBasisVec L N γ₀⟫_ℝ / deriv (evenTestFun L v₀) γ₀ :=
  ⟨eventually_evenTestFun_implicitZeroMap_eq_zero hL hzero hderiv, by
    rw [fderiv_implicitZeroMap hL hderiv, implicitZeroSensitivityCLM_apply]⟩

/-- Coordinate partial-derivative formula `∂γ / ∂v_k = -φ_k(γ₀) / deriv (evenTestFun L v₀) γ₀`. -/
theorem implicitZeroSensitivity_single {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ}
    (hzero : evenTestFun L v₀ γ₀ = 0) (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) (k : Fin (N + 1)) :
    (∀ᶠ v in 𝓝 v₀, evenTestFun L v (implicitZeroMap hL hderiv v) = 0) ∧
      fderiv ℝ (implicitZeroMap hL hderiv) v₀ (EuclideanSpace.single k 1) =
        -fourierMellinBasisVec L N γ₀ k / deriv (evenTestFun L v₀) γ₀ := by
  refine ⟨eventually_evenTestFun_implicitZeroMap_eq_zero hL hzero hderiv, ?_⟩
  rw [(implicitZeroSensitivity_apply hL hzero hderiv (EuclideanSpace.single k 1)).2]; congr 2
  rw [real_inner_comm, ← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]

/-- Zero sensitivity coefficient `‖φ(γ)‖₂ / |F'_even(γ)|` governing first-order perturbation of a
simple zero `γ` under eigenvector perturbations `δv`. -/
def zeroSensitivity {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) : ℝ :=
  ‖fourierMellinBasisVec L N γ‖ / |deriv (evenTestFun L v) γ|

/-- Definitional expansion of `zeroSensitivity`. -/
theorem zeroSensitivity_def {N : ℕ} (L : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) (γ : ℝ) :
    zeroSensitivity L v γ = ‖fourierMellinBasisVec L N γ‖ / |deriv (evenTestFun L v) γ| := by rfl

/-- Strict positivity of `zeroSensitivity L v γ` when `φ(γ) ≠ 0` and `F'_even(γ) ≠ 0`. -/
theorem zeroSensitivity_pos {N : ℕ} {L : ℝ} {v : EuclideanSpace ℝ (Fin (N + 1))} {γ : ℝ}
    (hφ : fourierMellinBasisVec L N γ ≠ 0) (hd : deriv (evenTestFun L v) γ ≠ 0) :
    0 < zeroSensitivity L v γ := div_pos (norm_pos_iff.mpr hφ) (abs_pos.mpr hd)

/-- Operator norm identity at a simple zero `(v₀, γ₀)`: `implicitZeroMap hL hderiv` tracks the
local zero locus and `‖fderiv ℝ (implicitZeroMap hL hderiv) v₀‖ = ‖φ(γ₀)‖ / |F'_even(γ₀)|`. -/
theorem implicitZeroSensitivity_opNorm {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v₀ : EuclideanSpace ℝ (Fin (N + 1))} {γ₀ : ℝ}
    (hzero : evenTestFun L v₀ γ₀ = 0) (hderiv : deriv (evenTestFun L v₀) γ₀ ≠ 0) :
    (∀ᶠ v in 𝓝 v₀, evenTestFun L v (implicitZeroMap hL hderiv v) = 0) ∧
      ‖fderiv ℝ (implicitZeroMap hL hderiv) v₀‖ =
        ‖fourierMellinBasisVec L N γ₀‖ / |deriv (evenTestFun L v₀) γ₀| :=
  ⟨eventually_evenTestFun_implicitZeroMap_eq_zero hL hzero hderiv, by
    rw [fderiv_implicitZeroMap hL hderiv, norm_implicitZeroSensitivityCLM]⟩

/-- Non-asymptotic mean-value perturbation bound for zeros of `evenTestFun`. -/
theorem abs_zero_sub_le_of_deriv_lower_bound {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v_inf v_c : EuclideanSpace ℝ (Fin (N + 1))} {γ_inf γ_c δ : ℝ}
    (h_inf : evenTestFun L v_inf γ_inf = 0) (h_c : evenTestFun L v_c γ_c = 0)
    (hδ : 0 < δ) (hslope : ∀ ξ ∈ Set.uIcc γ_c γ_inf, δ ≤ |deriv (evenTestFun L v_c) ξ|) :
    |γ_c - γ_inf| ≤ (‖fourierMellinBasisVec L N γ_inf‖ / δ) * ‖v_c - v_inf‖ := by
  by_cases heq : γ_c = γ_inf
  · subst heq; rw [sub_self, abs_zero]; positivity
  · have hdiff_all : ∀ x : ℝ, DifferentiableAt ℝ (evenTestFun L v_c) x := fun x ↦
      (hasDerivAt_evenTestFun hL v_c x).differentiableAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (evenTestFun L v_c) (min_lt_max.mpr heq)
      (fun x _ ↦ (hdiff_all x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff_all x).differentiableWithinAt)
    have hpair : max γ_c γ_inf - min γ_c γ_inf = |γ_c - γ_inf| ∧
        |evenTestFun L v_c (max γ_c γ_inf) - evenTestFun L v_c (min γ_c γ_inf)| =
          |evenTestFun L v_c γ_c - evenTestFun L v_c γ_inf| := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)], abs_sub_comm _ _⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        exact ⟨(abs_of_pos (sub_pos.mpr hgt)).symm, rfl⟩
    have hpos_ba : 0 < |γ_c - γ_inf| := abs_sub_pos.mpr heq
    have hmvt : δ * |γ_c - γ_inf| ≤ |evenTestFun L v_c γ_c - evenTestFun L v_c γ_inf| := by
      have h1 := hslope ξ (Set.Ioo_subset_Icc_self hξ_mem)
      rwa [hξ_eq, abs_div, hpair.2, hpair.1, abs_of_pos hpos_ba, le_div_iff₀ hpos_ba] at h1
    have hlip : |evenTestFun L v_c γ_c - evenTestFun L v_c γ_inf| ≤
        ‖v_c - v_inf‖ * ‖fourierMellinBasisVec L N γ_inf‖ := by
      rw [h_c, zero_sub, abs_neg, ← sub_zero (evenTestFun L v_c γ_inf), ← h_inf]
      exact abs_evenTestFun_sub_le L v_c v_inf γ_inf
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith

/-- Multi-zero relative-rate bound under two-sided bound saturation (`0 ≤ η < 1`, `v_c ≠ v_inf`). -/
theorem relativeZeroError_bounds_of_saturation {N : ℕ} {L : ℝ}
    {v_inf v_c : EuclideanSpace ℝ (Fin (N + 1))} {γ₁ γⱼ γ₁_c γⱼ_c η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hvc : v_c ≠ v_inf)
    (hφ₁ : fourierMellinBasisVec L N γ₁ ≠ 0) (hd₁ : deriv (evenTestFun L v_inf) γ₁ ≠ 0)
    (h₁_lo : (1 - η) * zeroSensitivity L v_inf γ₁ * ‖v_c - v_inf‖ ≤ |γ₁_c - γ₁|)
    (h₁_hi : |γ₁_c - γ₁| ≤ (1 + η) * zeroSensitivity L v_inf γ₁ * ‖v_c - v_inf‖)
    (hⱼ_lo : (1 - η) * zeroSensitivity L v_inf γⱼ * ‖v_c - v_inf‖ ≤ |γⱼ_c - γⱼ|)
    (hⱼ_hi : |γⱼ_c - γⱼ| ≤ (1 + η) * zeroSensitivity L v_inf γⱼ * ‖v_c - v_inf‖) :
    (1 - η) / (1 + η) * (zeroSensitivity L v_inf γⱼ / zeroSensitivity L v_inf γ₁) ≤
        |γⱼ_c - γⱼ| / |γ₁_c - γ₁| ∧
      |γⱼ_c - γⱼ| / |γ₁_c - γ₁| ≤
        (1 + η) / (1 - η) * (zeroSensitivity L v_inf γⱼ / zeroSensitivity L v_inf γ₁) := by
  set S₁ : ℝ := zeroSensitivity L v_inf γ₁; set Sⱼ : ℝ := zeroSensitivity L v_inf γⱼ
  set ε : ℝ := ‖v_c - v_inf‖
  have h1m : 0 < 1 - η := sub_pos.mpr hη1; have h1p : 0 < 1 + η := by linarith [hη0]
  have hε : 0 < ε := norm_sub_pos_iff.mpr hvc; have hS₁ : 0 < S₁ := zeroSensitivity_pos hφ₁ hd₁
  have hSⱼ : 0 ≤ Sⱼ := div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hden_lo_pos : 0 < (1 - η) * S₁ * ε := mul_pos (mul_pos h1m hS₁) hε
  have hγ₁_pos : 0 < |γ₁_c - γ₁| := hden_lo_pos.trans_le h₁_lo
  exact ⟨(by field_simp [h1p.ne', hS₁.ne', hε.ne'] :
        (1 - η) / (1 + η) * (Sⱼ / S₁) = ((1 - η) * Sⱼ * ε) / ((1 + η) * S₁ * ε)).trans_le <|
      (div_le_div_of_nonneg_left (by positivity) hγ₁_pos h₁_hi).trans
        (div_le_div_of_nonneg_right hⱼ_lo hγ₁_pos.le),
    (div_le_div_of_nonneg_right hⱼ_hi hγ₁_pos.le).trans <|
      (div_le_div_of_nonneg_left (by positivity) hden_lo_pos h₁_lo).trans_eq
        (by field_simp [h1m.ne', hS₁.ne', hε.ne'])⟩

/-- Exact directional-perturbation relative-rate limit along `v_inf + t • u` as `t → 0` (`t ≠ 0`)
for the implicit zero branches `implicitZeroMap hL hd₁` and `implicitZeroMap hL hdⱼ`. -/
theorem tendsto_relativeZeroError_along_ray {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v_inf u : EuclideanSpace ℝ (Fin (N + 1))} {γ₁ γⱼ : ℝ}
    (hzero₁ : evenTestFun L v_inf γ₁ = 0) (hzeroⱼ : evenTestFun L v_inf γⱼ = 0)
    (hd₁ : deriv (evenTestFun L v_inf) γ₁ ≠ 0) (hdⱼ : deriv (evenTestFun L v_inf) γⱼ ≠ 0)
    (hu₁ : ⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ ≠ 0) :
    (∀ᶠ v in 𝓝 v_inf, evenTestFun L v (implicitZeroMap hL hd₁ v) = 0 ∧
        evenTestFun L v (implicitZeroMap hL hdⱼ v) = 0) ∧
      Tendsto (fun t : ℝ ↦ |implicitZeroMap hL hdⱼ (v_inf + t • u) - γⱼ| /
          |implicitZeroMap hL hd₁ (v_inf + t • u) - γ₁|) (𝓝[≠] (0 : ℝ))
        (𝓝 ((|⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| / |deriv (evenTestFun L v_inf) γⱼ|) /
          (|⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| / |deriv (evenTestFun L v_inf) γ₁|))) := by
  refine ⟨(eventually_evenTestFun_implicitZeroMap_eq_zero hL hzero₁ hd₁).and
    (eventually_evenTestFun_implicitZeroMap_eq_zero hL hzeroⱼ hdⱼ), ?_⟩
  let ray : ℝ → EuclideanSpace ℝ (Fin (N + 1)) := fun t ↦ v_inf + t • u
  have hray0 : ray 0 = v_inf := by simp [ray]
  have hray_deriv : HasDerivAt ray u 0 := by
    simpa [ray] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v_inf
  have hf₁ : HasFDerivAt (implicitZeroMap hL hd₁) (implicitZeroSensitivityCLM L v_inf γ₁)
      (ray 0) := by rw [hray0]; exact hasFDerivAt_implicitZeroMap hL hd₁
  have hfⱼ : HasFDerivAt (implicitZeroMap hL hdⱼ) (implicitZeroSensitivityCLM L v_inf γⱼ)
      (ray 0) := by rw [hray0]; exact hasFDerivAt_implicitZeroMap hL hdⱼ
  have hslope₁ : Tendsto (fun t : ℝ ↦ |t⁻¹ * (implicitZeroMap hL hd₁ (ray t) - γ₁)|) (𝓝[≠] 0)
      (𝓝 |implicitZeroSensitivityCLM L v_inf γ₁ u|) := by
    simpa [zero_add, hray0, implicitZeroMap_self, smul_eq_mul] using
      (hf₁.comp_hasDerivAt (0 : ℝ) hray_deriv).tendsto_slope_zero.abs
  have hslopeⱼ : Tendsto (fun t : ℝ ↦ |t⁻¹ * (implicitZeroMap hL hdⱼ (ray t) - γⱼ)|) (𝓝[≠] 0)
      (𝓝 |implicitZeroSensitivityCLM L v_inf γⱼ u|) := by
    simpa [zero_add, hray0, implicitZeroMap_self, smul_eq_mul] using
      (hfⱼ.comp_hasDerivAt (0 : ℝ) hray_deriv).tendsto_slope_zero.abs
  have hD₁_eq : |implicitZeroSensitivityCLM L v_inf γ₁ u| =
      |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| / |deriv (evenTestFun L v_inf) γ₁| := by
    rw [implicitZeroSensitivityCLM_apply, abs_div, abs_neg]
  have hDⱼ_eq : |implicitZeroSensitivityCLM L v_inf γⱼ u| =
      |⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| / |deriv (evenTestFun L v_inf) γⱼ| := by
    rw [implicitZeroSensitivityCLM_apply, abs_div, abs_neg]
  have hdiv := hslopeⱼ.div hslope₁
    (hD₁_eq ▸ div_ne_zero (abs_ne_zero.mpr hu₁) (abs_ne_zero.mpr hd₁))
  rw [hDⱼ_eq, hD₁_eq] at hdiv; refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_abs : |t|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr ht)
  dsimp [ray]; rw [abs_mul, abs_mul, abs_inv, mul_div_mul_left _ _ ht_abs]

/-- Along a unit perturbation direction `u` (`‖u‖ = 1`) with lower directional alignment `0 < c₁`,
the relative zero-error ratio of `implicitZeroMap` branches converges to a limit between
`cⱼ * (S_j / S_1)` and `c₁⁻¹ * (S_j / S_1)`. -/
theorem tendsto_relativeZeroError_of_lower_alignment {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v_inf u : EuclideanSpace ℝ (Fin (N + 1))} {γ₁ γⱼ c₁ cⱼ : ℝ}
    (hu_norm : ‖u‖ = 1) (hc₁ : 0 < c₁)
    (hzero₁ : evenTestFun L v_inf γ₁ = 0) (hzeroⱼ : evenTestFun L v_inf γⱼ = 0)
    (hφ₁ : fourierMellinBasisVec L N γ₁ ≠ 0)
    (hd₁ : deriv (evenTestFun L v_inf) γ₁ ≠ 0) (hdⱼ : deriv (evenTestFun L v_inf) γⱼ ≠ 0)
    (halign₁ : c₁ * ‖fourierMellinBasisVec L N γ₁‖ ≤ |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ|)
    (halignⱼ : cⱼ * ‖fourierMellinBasisVec L N γⱼ‖ ≤ |⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ|) :
    let limVal := (|⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| / |deriv (evenTestFun L v_inf) γⱼ|) /
      (|⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| / |deriv (evenTestFun L v_inf) γ₁|)
    (∀ᶠ v in 𝓝 v_inf, evenTestFun L v (implicitZeroMap hL hd₁ v) = 0 ∧
        evenTestFun L v (implicitZeroMap hL hdⱼ v) = 0) ∧
      Tendsto (fun t : ℝ ↦ |implicitZeroMap hL hdⱼ (v_inf + t • u) - γⱼ| /
        |implicitZeroMap hL hd₁ (v_inf + t • u) - γ₁|) (𝓝[≠] (0 : ℝ)) (𝓝 limVal) ∧
      cⱼ * (zeroSensitivity L v_inf γⱼ / zeroSensitivity L v_inf γ₁) ≤ limVal ∧
      limVal ≤ c₁⁻¹ * (zeroSensitivity L v_inf γⱼ / zeroSensitivity L v_inf γ₁) := by
  dsimp only
  have hu₁_pos : 0 < |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| :=
    (mul_pos hc₁ (norm_pos_iff.mpr hφ₁)).trans_le halign₁
  have hcs₁ : |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| ≤ ‖fourierMellinBasisVec L N γ₁‖ := by
    simpa [hu_norm, one_mul] using abs_real_inner_le_norm u (fourierMellinBasisVec L N γ₁)
  have hcsⱼ : |⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| ≤ ‖fourierMellinBasisVec L N γⱼ‖ := by
    simpa [hu_norm, one_mul] using abs_real_inner_le_norm u (fourierMellinBasisVec L N γⱼ)
  have hd₁_pos : 0 < |deriv (evenTestFun L v_inf) γ₁| := abs_pos.mpr hd₁
  have hdⱼ_pos : 0 < |deriv (evenTestFun L v_inf) γⱼ| := abs_pos.mpr hdⱼ
  have hS₁_pos : 0 < zeroSensitivity L v_inf γ₁ := zeroSensitivity_pos hφ₁ hd₁
  obtain ⟨hzeros, hlim⟩ :=
    tendsto_relativeZeroError_along_ray hL hzero₁ hzeroⱼ hd₁ hdⱼ (abs_pos.mp hu₁_pos)
  refine ⟨hzeros, hlim, ?_, ?_⟩
  · have hnum : cⱼ * zeroSensitivity L v_inf γⱼ ≤
        |⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| / |deriv (evenTestFun L v_inf) γⱼ| := by
      rw [zeroSensitivity_def, ← mul_div_assoc]; exact div_le_div_of_nonneg_right halignⱼ hdⱼ_pos.le
    have hden : |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| / |deriv (evenTestFun L v_inf) γ₁| ≤
        zeroSensitivity L v_inf γ₁ := div_le_div_of_nonneg_right hcs₁ hd₁_pos.le
    exact (mul_div_assoc _ _ _).symm.trans_le <|
      (div_le_div_of_nonneg_right hnum hS₁_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (div_pos hu₁_pos hd₁_pos) hden)
  · have hnum : |⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| / |deriv (evenTestFun L v_inf) γⱼ| ≤
        zeroSensitivity L v_inf γⱼ := div_le_div_of_nonneg_right hcsⱼ hdⱼ_pos.le
    have hden : c₁ * zeroSensitivity L v_inf γ₁ ≤
        |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| / |deriv (evenTestFun L v_inf) γ₁| := by
      rw [zeroSensitivity_def, ← mul_div_assoc]; exact div_le_div_of_nonneg_right halign₁ hd₁_pos.le
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans <|
      (div_le_div_of_nonneg_left (by rw [zeroSensitivity_def]; positivity) (mul_pos hc₁ hS₁_pos)
        hden).trans_eq (by field_simp [hc₁.ne', hS₁_pos.ne'])

/-- Under unit directional alignment `|⟪u, φ(γ_m)⟫_ℝ| = ‖φ(γ_m)‖` (`m ∈ {1, j}`, `φ(γ₁) ≠ 0`),
the directional relative-error limit of `implicitZeroMap` branches equals
`zeroSensitivity L v_inf γⱼ / zeroSensitivity L v_inf γ₁` identically. -/
theorem tendsto_relativeZeroError_eq_sensitivity_ratio {N : ℕ} {L : ℝ} (hL : 0 < L)
    {v_inf u : EuclideanSpace ℝ (Fin (N + 1))} {γ₁ γⱼ : ℝ}
    (hzero₁ : evenTestFun L v_inf γ₁ = 0) (hzeroⱼ : evenTestFun L v_inf γⱼ = 0)
    (hφ₁ : fourierMellinBasisVec L N γ₁ ≠ 0)
    (hd₁ : deriv (evenTestFun L v_inf) γ₁ ≠ 0) (hdⱼ : deriv (evenTestFun L v_inf) γⱼ ≠ 0)
    (halign₁ : |⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ| = ‖fourierMellinBasisVec L N γ₁‖)
    (halignⱼ : |⟪u, fourierMellinBasisVec L N γⱼ⟫_ℝ| = ‖fourierMellinBasisVec L N γⱼ‖) :
    (∀ᶠ v in 𝓝 v_inf,
        evenTestFun L v (implicitZeroMap hL hd₁ v) = 0 ∧
          evenTestFun L v (implicitZeroMap hL hdⱼ v) = 0) ∧
      Tendsto
        (fun t : ℝ ↦ |implicitZeroMap hL hdⱼ (v_inf + t • u) - γⱼ| /
          |implicitZeroMap hL hd₁ (v_inf + t • u) - γ₁|)
        (𝓝[≠] (0 : ℝ)) (𝓝 (zeroSensitivity L v_inf γⱼ / zeroSensitivity L v_inf γ₁)) := by
  have hu₁ : ⟪u, fourierMellinBasisVec L N γ₁⟫_ℝ ≠ 0 :=
    abs_ne_zero.mp (halign₁.symm ▸ norm_ne_zero_iff.mpr hφ₁)
  obtain ⟨hzeros, hlim⟩ := tendsto_relativeZeroError_along_ray hL hzero₁ hzeroⱼ hd₁ hdⱼ hu₁
  rw [halign₁, halignⱼ, ← zeroSensitivity_def, ← zeroSensitivity_def] at hlim
  exact ⟨hzeros, hlim⟩

/-! ### 4. Montgomery spacing rescaling, `RiemannHypothesis` link, and `c = 13` witness -/

/-- Montgomery's local zero-spacing rescaling `γ ↦ γ log(γ / (2π)) / (2π)`, normalizing the mean
spacing of Riemann zeros at height `γ` to unity. -/
def montgomeryRescale (γ : ℝ) : ℝ := γ * Real.log (γ / (2 * Real.pi)) / (2 * Real.pi)

/-- Definitional expansion of `montgomeryRescale`. -/
theorem montgomeryRescale_def (γ : ℝ) :
    montgomeryRescale γ = γ * Real.log (γ / (2 * Real.pi)) / (2 * Real.pi) := by rfl

/-- Expressing `montgomeryRescale` via `RiemannZeta.PairCorrelation.logScale`. -/
theorem montgomeryRescale_eq_mul_logScale (γ : ℝ) :
    montgomeryRescale γ = γ * RiemannZeta.PairCorrelation.logScale (γ / (2 * Real.pi)) := by
  rw [montgomeryRescale_def, RiemannZeta.PairCorrelation.logScale_def, mul_div_assoc]

/-- Exact derivative of `montgomeryRescale` for `2π < γ`:
`d/dγ (γ log(γ / (2π)) / (2π)) = (log(γ / (2π)) + 1) / (2π)`. -/
theorem hasDerivAt_montgomeryRescale {γ : ℝ} (hγ : 2 * Real.pi < γ) :
    HasDerivAt montgomeryRescale ((Real.log (γ / (2 * Real.pi)) + 1) / (2 * Real.pi)) γ := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hγ_pos : 0 < γ := h2pi_pos.trans hγ
  have hquot_ne : γ / (2 * Real.pi) ≠ 0 := (div_pos hγ_pos h2pi_pos).ne'
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / (2 * Real.pi)) (1 / (2 * Real.pi)) γ := by
    simpa [one_div] using (hasDerivAt_id' γ).div_const (2 * Real.pi)
  have hprod := (hasDerivAt_id' γ).mul (hdiv.log hquot_ne)
  have hval :
      (1 * Real.log (γ / (2 * Real.pi)) + γ * ((1 / (2 * Real.pi)) / (γ / (2 * Real.pi)))) /
        (2 * Real.pi) = (Real.log (γ / (2 * Real.pi)) + 1) / (2 * Real.pi) := by
    congr 1; field_simp [hγ_pos.ne', Real.pi_ne_zero]
  rw [show montgomeryRescale = fun u ↦ u * Real.log (u / (2 * Real.pi)) / (2 * Real.pi) from rfl,
    ← hval]
  exact hprod.div_const (2 * Real.pi)

/-- Strict positivity of `deriv montgomeryRescale γ` on `(2π, ∞)`. -/
theorem deriv_montgomeryRescale_pos {γ : ℝ} (hγ : 2 * Real.pi < γ) :
    0 < deriv montgomeryRescale γ := by
  rw [(hasDerivAt_montgomeryRescale hγ).deriv]
  have hlog_pos : 0 < Real.log (γ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr hγ)
  positivity

/-- Strict monotonicity of `montgomeryRescale` on `(2π, ∞)`. -/
theorem strictMonoOn_montgomeryRescale :
    StrictMonoOn montgomeryRescale (Set.Ioi (2 * Real.pi)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (2 * Real.pi))
    (fun _ hγ ↦ (hasDerivAt_montgomeryRescale hγ).continuousAt.continuousWithinAt) fun _ hγ ↦ ?_
  rw [interior_Ioi] at hγ; exact deriv_montgomeryRescale_pos hγ

/-- Critical-line parameterization `s(γ) = 1 / 2 + i γ` (`γ : ℝ`). -/
def criticalLineParam (γ : ℝ) : ℂ := 1 / 2 + Complex.I * (γ : ℂ)

/-- Definitional expansion of `criticalLineParam`. -/
theorem criticalLineParam_def (γ : ℝ) :
    criticalLineParam γ = 1 / 2 + Complex.I * (γ : ℂ) := by rfl

/-- Every point `criticalLineParam γ` (`γ : ℝ`) has real part `1 / 2`. -/
@[simp, grind =]
theorem criticalLineParam_re (γ : ℝ) : (criticalLineParam γ).re = 1 / 2 := by
  simp [criticalLineParam_def]

/-- Imaginary part of `criticalLineParam γ`. -/
@[simp, grind =]
theorem criticalLineParam_im (γ : ℝ) : (criticalLineParam γ).im = γ := by
  simp [criticalLineParam_def]

/-- Equivalence between `RiemannHypothesis` and the statement that every nontrivial zero of
`riemannZeta` is of the form `criticalLineParam γ` (`1 / 2 + i γ`) for a real parameter `γ : ℝ`. -/
theorem riemannHypothesis_iff_exists_criticalLineParam :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
        ∃ γ : ℝ, s = criticalLineParam γ := by
  refine ⟨fun hRH s hζ htriv hs1 ↦ ⟨s.im, ?_⟩, fun h s hζ htriv hs1 ↦ ?_⟩
  · have hre : s.re = 1 / 2 := hRH s hζ htriv hs1
    exact Complex.ext (by rw [criticalLineParam_re, hre]) (by rw [criticalLineParam_im])
  · obtain ⟨γ, rfl⟩ := h s hζ htriv hs1; exact criticalLineParam_re γ

/-- Closed-form evaluation of `evenTestFun L (EuclideanSpace.single 0 1) γ` for `0 < L` and `γ ≠ 0`:
`F_even(γ) = 2 * (√L)⁻¹ * sin(γ L / 2) / γ`. -/
theorem evenTestFun_single_zero_of_ne {N : ℕ} {L : ℝ} (hL : 0 < L) {γ : ℝ} (hγ : γ ≠ 0) :
    evenTestFun L (EuclideanSpace.single (0 : Fin (N + 1)) 1) γ =
      2 * (Real.sqrt L)⁻¹ * Real.sin (γ * L / 2) / γ := by
  rw [evenTestFun_def]; simp_rw [evenSectorFun_single, one_mul, evenBasisFun_zero]
  let G : ℝ → ℝ := fun y ↦ (Real.sqrt L)⁻¹ * Real.sin (γ * (y - L / 2)) / γ
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) L,
      HasDerivAt G ((Real.sqrt L)⁻¹ * Real.cos (γ * (y - L / 2))) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ γ * (t - L / 2)) γ y := by
      simpa using ((hasDerivAt_id y).sub_const (L / 2)).const_mul γ
    convert (hlin.sin.const_mul (Real.sqrt L)⁻¹).div_const γ using 1
    field_simp [hγ, (Real.sqrt_pos.mpr hL).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  dsimp [G]
  rw [show γ * (L - L / 2) = γ * L / 2 by ring,
    show γ * (0 - L / 2) = -(γ * L / 2) by ring, Real.sin_neg]; ring

private lemma evenTestFun_neg_single_zero_at_harmonic {N : ℕ} {L : ℝ} (hL : 0 < L)
    {m : ℤ} (hm : m ≠ 0) :
    let v : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single 0 (-1)
    let γ : ℝ := 2 * (m : ℝ) * Real.pi / L
    evenTestFun L v γ = 0 ∧
      deriv (evenTestFun L v) γ =
        -Real.cos ((m : ℝ) * Real.pi) * Real.sqrt L * L / (2 * (m : ℝ) * Real.pi) := by
  dsimp only
  set v : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single 0 (-1)
  set γ : ℝ := 2 * (m : ℝ) * Real.pi / L
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hγ_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hmR) Real.pi_ne_zero)
    hL.ne'
  have hv_smul : v = (-1 : ℝ) • EuclideanSpace.single (0 : Fin (N + 1)) 1 := by
    ext k; simp [v]; split_ifs <;> ring
  have hF_fun : ∀ γ' : ℝ,
      evenTestFun L v γ' = -evenTestFun L (EuclideanSpace.single (0 : Fin (N + 1)) 1) γ' :=
    fun γ' ↦ by
      rw [hv_smul, evenTestFun_eq_inner, evenTestFun_eq_inner, real_inner_smul_left, neg_one_mul]
  have harg : γ * L / 2 = (m : ℝ) * Real.pi := by dsimp [γ]; field_simp [hL.ne']
  have hsin0 : Real.sin (γ * L / 2) = 0 := by rw [harg]; exact Real.sin_int_mul_pi m
  refine ⟨by rw [hF_fun γ, evenTestFun_single_zero_of_ne hL hγ_ne, hsin0]; simp, ?_⟩
  let H : ℝ → ℝ := fun γ' ↦ -(2 * (Real.sqrt L)⁻¹ * Real.sin (γ' * L / 2) / γ')
  have hH_ev : evenTestFun L v =ᶠ[𝓝 γ] H := by
    filter_upwards [isOpen_ne.mem_nhds hγ_ne] with γ' hγ'
    dsimp [H]; rw [hF_fun γ', evenTestFun_single_zero_of_ne hL hγ']
  have hlin : HasDerivAt (fun γ' : ℝ ↦ γ' * L / 2) (L / 2) γ := by
    simpa [mul_div_assoc] using (hasDerivAt_id' γ).mul_const (L / 2)
  have hquot := ((hlin.sin.const_mul (2 * (Real.sqrt L)⁻¹)).div (hasDerivAt_id' γ) hγ_ne).neg
  rw [(hquot.congr_of_eventuallyEq hH_ev).deriv, hsin0, harg]
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hsqrt_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  dsimp [γ]; field_simp [hL.ne', hsqrt_ne, Real.pi_ne_zero, hmR]; rw [hsq]; ring

private lemma fourierMellinBasisVec_ne_zero_of_cos_eq {N : ℕ} {L : ℝ} (hL : 0 < L)
    {γ a : ℝ} (ha : a ≠ 0) (k : Fin (N + 1))
    (hcos : ∀ y : ℝ, Real.cos (γ * (y - L / 2)) = a * evenBasisFun L N k y) :
    fourierMellinBasisVec L N γ ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ w k) h0
  simp only [PiLp.zero_apply, fourierMellinBasisVec_apply] at hcoord
  have hcongr : (∫ y in (0 : ℝ)..L, evenBasisFun L N k y * Real.cos (γ * (y - L / 2))) =
      a * ∫ y in (0 : ℝ)..L, evenBasisFun L N k y * evenBasisFun L N k y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [hcos y]; ring
  rw [hcongr, integral_evenBasisFun_mul hL N k k, ite_eq_left rfl, mul_one] at hcoord
  exact ha hcoord

/-- Concrete non-degenerate intended-domain joint non-vacuity certificate at the benchmark cutoff
`c = 13` (`λ = √13`, `L = log 13 = 2 log λ`, `N = 2`, even-sector dimension `3`, full Galerkin
dimension `5`, smooth kernel `D(y) = exp(-y)`, unit vector `v = -e_0`, and two distinct simple
zeros `γ₁ = 2π / L` and `γ₂ = 4π / L`): simultaneously establishes `1 < λ`, `0 < L`,
`L = 2 log λ`, exact `CCM = CvS` `5 × 5` Galerkin matrix equality, `‖v‖ = 1`, `γ₁ ≠ γ₂`,
simultaneous vanishing of `fourierMellinTransform` and `evenTestFun` at both `γ₁` and `γ₂`,
`0 < deriv (evenTestFun L v) γ₁`, `deriv (evenTestFun L v) γ₂ < 0`, strict positivity of both
`zeroSensitivity` coefficients, and concrete instantiation of both local `implicitZeroMap` zero
branches around `v`. -/
theorem intendedDomain_cutoff13_nonvacuous :
    let lam : ℝ := Real.sqrt 13
    let L : ℝ := Real.log 13
    let D : ℝ → ℝ := fun y ↦ Real.exp (-y)
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-1)
    let γ₁ : ℝ := 2 * Real.pi / L
    let γ₂ : ℝ := 4 * Real.pi / L
    1 < lam ∧ 0 < L ∧ L = 2 * Real.log lam ∧
      ccmGalerkinMatrix 2 L D = cvsGalerkinMatrix 2 L D ∧ ‖v‖ = 1 ∧ γ₁ ≠ γ₂ ∧
      fourierMellinTransform lam v (γ₁ : ℂ) = 0 ∧ evenTestFun L v γ₁ = 0 ∧
      fourierMellinTransform lam v (γ₂ : ℂ) = 0 ∧ evenTestFun L v γ₂ = 0 ∧
      0 < deriv (evenTestFun L v) γ₁ ∧ deriv (evenTestFun L v) γ₂ < 0 ∧
      0 < zeroSensitivity L v γ₁ ∧ 0 < zeroSensitivity L v γ₂ ∧
      ∃ (hL : 0 < L) (hd₁ : deriv (evenTestFun L v) γ₁ ≠ 0)
        (hd₂ : deriv (evenTestFun L v) γ₂ ≠ 0),
        implicitZeroMap hL hd₁ v = γ₁ ∧ implicitZeroMap hL hd₂ v = γ₂ ∧
          ∀ᶠ w in 𝓝 v,
            evenTestFun L w (implicitZeroMap hL hd₁ w) = 0 ∧
              evenTestFun L w (implicitZeroMap hL hd₂ w) = 0 := by
  dsimp only
  set lam : ℝ := Real.sqrt 13
  set L : ℝ := Real.log 13
  set D : ℝ → ℝ := fun y ↦ Real.exp (-y)
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-1)
  set γ₁ : ℝ := 2 * Real.pi / L
  set γ₂ : ℝ := 4 * Real.pi / L
  have hlam : 1 < lam := by dsimp [lam]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL_eq : L = 2 * Real.log lam := by dsimp [L, lam]; rw [Real.log_sqrt (by norm_num)]; ring
  have hmat : ccmGalerkinMatrix 2 L D = cvsGalerkinMatrix 2 L D :=
    ccmGalerkinMatrix_eq_cvsGalerkinMatrix 2 hL (Continuous.intervalIntegrable (by fun_prop) 0 L)
  have hv_norm : ‖v‖ = 1 := by dsimp [v]; simp
  have hγ_ne : γ₁ ≠ γ₂ :=
    (div_lt_div_of_pos_right (by linarith [Real.pi_pos] : 2 * Real.pi < 4 * Real.pi) hL).ne
  have hm₁ := evenTestFun_neg_single_zero_at_harmonic (N := 2) hL (by decide : (1 : ℤ) ≠ 0)
  have hm₂ := evenTestFun_neg_single_zero_at_harmonic (N := 2) hL (by decide : (2 : ℤ) ≠ 0)
  have hγ₁_eq : 2 * ((1 : ℤ) : ℝ) * Real.pi / L = γ₁ := by dsimp [γ₁]; ring
  have hγ₂_eq : 2 * ((2 : ℤ) : ℝ) * Real.pi / L = γ₂ := by dsimp [γ₂]; ring
  have hF₁ : evenTestFun L v γ₁ = 0 := by simpa only [hγ₁_eq] using hm₁.1
  have hF₂ : evenTestFun L v γ₂ = 0 := by simpa only [hγ₂_eq] using hm₂.1
  have hFM₁ : fourierMellinTransform lam v (γ₁ : ℂ) = 0 := by
    rw [fourierMellinTransform_ofReal hlam v γ₁, ← hL_eq, hF₁, Complex.ofReal_zero]
  have hFM₂ : fourierMellinTransform lam v (γ₂ : ℂ) = 0 := by
    rw [fourierMellinTransform_ofReal hlam v γ₂, ← hL_eq, hF₂, Complex.ofReal_zero]
  have hd₁_pos : 0 < deriv (evenTestFun L v) γ₁ := by
    have hd := hm₁.2; rw [hγ₁_eq, Int.cast_one, one_mul, Real.cos_pi] at hd
    rw [hd, show -(-1) * Real.sqrt L * L / (2 * (1 : ℝ) * Real.pi) =
      Real.sqrt L * L / (2 * Real.pi) by ring]; positivity
  have hd₂_neg : deriv (evenTestFun L v) γ₂ < 0 := by
    have hd := hm₂.2; rw [hγ₂_eq, Int.cast_ofNat, Real.cos_two_pi] at hd
    rw [hd, show -1 * Real.sqrt L * L / (2 * (2 : ℝ) * Real.pi) =
      -(Real.sqrt L * L / (4 * Real.pi)) by ring]; exact neg_lt_zero.mpr (by positivity)
  have hsqrt : Real.sqrt (L / 2) * Real.sqrt (2 / L) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (L / 2) * (2 / L) = 1 by field_simp [hL.ne'], Real.sqrt_one]
  have hsqrt_pos : 0 < Real.sqrt (L / 2) := Real.sqrt_pos.mpr (by positivity)
  have hφ₁_ne : fourierMellinBasisVec L 2 γ₁ ≠ 0 := by
    refine fourierMellinBasisVec_ne_zero_of_cos_eq hL (neg_ne_zero.mpr hsqrt_pos.ne') 1 fun y ↦ ?_
    have h1 : γ₁ * (y - L / 2) = 2 * Real.pi * y / L - Real.pi := by dsimp [γ₁]; field_simp [hL.ne']
    rw [h1, Real.cos_sub_pi, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, evenBasisFun_succ]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add]
    rw [show 2 * Real.pi * 1 * y / L = 2 * Real.pi * y / L by ring]
    calc
      -Real.cos (2 * Real.pi * y / L) = -(1 * Real.cos (2 * Real.pi * y / L)) := by ring
      _ = -Real.sqrt (L / 2) * (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * y / L)) := by
          rw [← hsqrt]; ring
  have hφ₂_ne : fourierMellinBasisVec L 2 γ₂ ≠ 0 := by
    refine fourierMellinBasisVec_ne_zero_of_cos_eq hL hsqrt_pos.ne' 2 fun y ↦ ?_
    have h1 : γ₂ * (y - L / 2) = 2 * Real.pi * 2 * y / L + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [γ₂]; push_cast; field_simp [hL.ne']; ring
    rw [h1, Real.cos_add_int_mul_two_pi, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      evenBasisFun_succ]
    simp only [Fin.val_one, Nat.cast_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    calc
      Real.cos (2 * Real.pi * 2 * y / L) = 1 * Real.cos (2 * Real.pi * 2 * y / L) := by ring
      _ = Real.sqrt (L / 2) * (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * 2 * y / L)) := by
          rw [← hsqrt]; ring
  exact ⟨hlam, hL, hL_eq, hmat, hv_norm, hγ_ne, hFM₁, hF₁, hFM₂, hF₂, hd₁_pos, hd₂_neg,
    zeroSensitivity_pos hφ₁_ne hd₁_pos.ne', zeroSensitivity_pos hφ₂_ne hd₂_neg.ne,
    ⟨hL, hd₁_pos.ne', hd₂_neg.ne, implicitZeroMap_self hL hd₁_pos.ne',
      implicitZeroMap_self hL hd₂_neg.ne,
      (eventually_evenTestFun_implicitZeroMap_eq_zero hL hF₁ hd₁_pos.ne').and
        (eventually_evenTestFun_implicitZeroMap_eq_zero hL hF₂ hd₂_neg.ne)⟩⟩

end Papers.arxiv_2605_20224
