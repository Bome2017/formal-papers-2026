module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.KacRiceOneDim.SecondMoment
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Bochner.WienerAtom
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stationary Gaussian Processes, Bochner Spectral Representation, and Covariance Matrices

Foundational theory for stationary centered real Gaussian processes, symmetry and derivative parity
of the autocorrelation function `r`, the Bochner cosine spectral representation of `r`, `r'`, and
`r''`, strict curvature positivity `-r''(0) > 0`, uniform continuity of `r`, `r'`, and `r''`, and
the stationary `2 × 2` (`covMatP`) and `4 × 4` (`covMatQ`) 1-jet covariance matrices.

## Main declarations

- `Papers.arxiv_2605_25278.IsStationaryCenteredGaussianProcess`: stationary centered real
  Gaussian process predicate with accessors `isGaussianProcess`, `integral_eq_zero`, `cov_sub`,
  symmetry `r_even`, derivative parity `deriv_r_odd`, `deriv_r_zero`, `deriv2_r_even`, and
  autocovariance bounds `r_zero_nonneg`, `abs_r_le_r_zero`.
- `Papers.arxiv_2605_25278.statKernel`: stationary two-argument kernel `(s, t) ↦ r (t - s)`
  with symmetry `statKernel_symm`, regularity `contDiff_statKernel`, and partial derivatives
  `r10_statKernel`, `r01_statKernel`, `r11_statKernel`.
- `Papers.arxiv_2605_25278.exists_spectralMeasure`: Bochner cosine spectral measure and
  spectral derivative representations for `C²` stationary centered Gaussian processes, together
  with `neg_deriv2_r_zero_pos`, `abs_deriv2_r_le`, `sub_deriv2_r_zero_nonneg`, and uniform
  continuity (`uniformContinuous_r`, `uniformContinuous_deriv_r`, `uniformContinuous_deriv2_r`).
- `Papers.arxiv_2605_25278.covMatP` and `Papers.arxiv_2605_25278.covMatQ`: stationary
  single-time `2 × 2` and two-time `4 × 4` 1-jet covariance matrices, `kacCovPair_statKernel_eq`,
  `det_covMatP`, `posDef_covMatP`, and `kacCovQuad_statKernel_eq`.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `section:description_of_problem`, `eq:correlation_mat_P_main`, `eq:correlation_mat_Q_main`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix ComplexConjugate ComplexOrder

namespace Papers.arxiv_2605_25278

/-! ### 1. Stationary Centered Gaussian Processes and Derivative Parity -/

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` on `(Ω, P)` is a **stationary centered
Gaussian process** with autocorrelation function `r : ℝ → ℝ` if `X` is a Gaussian process under `P`,
every marginal `X t` has zero expectation, and `∫ ω, X s ω * X (s + t) ω ∂P = r t` for all
`s, t : ℝ`. -/
def IsStationaryCenteredGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) (r : ℝ → ℝ) : Prop :=
  IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧ (∀ s t, ∫ ω, X s ω * X (s + t) ω ∂P = r t)

/-- Definitional expansion of `IsStationaryCenteredGaussianProcess`. -/
theorem isStationaryCenteredGaussianProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) (r : ℝ → ℝ) : IsStationaryCenteredGaussianProcess X P r =
      (IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧
        (∀ s t, ∫ ω, X s ω * X (s + t) ω ∂P = r t)) := by rfl

@[simp, grind =]
theorem isStationaryCenteredGaussianProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ} : IsStationaryCenteredGaussianProcess X P r ↔
      IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧
        (∀ s t, ∫ ω, X s ω * X (s + t) ω ∂P = r t) := by exact Iff.rfl

section StationaryBasic

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

/-- Underlying `IsGaussianProcess` property of a stationary centered Gaussian process. -/
theorem IsStationaryCenteredGaussianProcess.isGaussianProcess
    (hX : IsStationaryCenteredGaussianProcess X P r) : IsGaussianProcess X P := hX.1

/-- Zero-mean property `∫ ω, X t ω ∂P = 0` of a stationary centered Gaussian process. -/
theorem IsStationaryCenteredGaussianProcess.integral_eq_zero
    (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) : ∫ ω, X t ω ∂P = 0 := hX.2.1 t

/-- Two-time covariance identity `∫ ω, X s ω * X t ω ∂P = r (t - s)` for a stationary centered
Gaussian process. -/
theorem IsStationaryCenteredGaussianProcess.cov_sub
    (hX : IsStationaryCenteredGaussianProcess X P r) (s t : ℝ) :
    ∫ ω, X s ω * X t ω ∂P = r (t - s) := by
  simpa [add_sub_cancel] using hX.2.2 s (t - s)

/-- Nonnegativity `0 ≤ r 0` of the variance of a stationary centered Gaussian process. -/
theorem r_zero_nonneg (hX : IsStationaryCenteredGaussianProcess X P r) : 0 ≤ r 0 := by
  have h0 : ∫ ω, X 0 ω * X 0 ω ∂P = r 0 := by simpa using hX.cov_sub 0 0
  rw [← h0]; exact integral_nonneg fun ω ↦ mul_self_nonneg (X 0 ω)

/-- Cauchy–Schwarz bound `|r t| ≤ r 0` for a stationary centered Gaussian process. -/
theorem abs_r_le_r_zero (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    |r t| ≤ r 0 := by
  have h0 : MemLp (X 0) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
  have ht : MemLp (X t) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h0 ht
  have hcov0t : ∫ ω, X 0 ω * X t ω ∂P = r t := by simpa using hX.cov_sub 0 t
  have hcov00 : ∫ ω, X 0 ω ^ 2 ∂P = r 0 := by
    simpa [sq] using hX.cov_sub 0 0
  have hcovtt : ∫ ω, X t ω ^ 2 ∂P = r 0 := by
    simpa [sq, sub_self] using hX.cov_sub t t
  rw [hcov0t, hcov00, hcovtt, ← sq] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (r_zero_nonneg hX))

/-- Evenness `r (-t) = r t` of the autocorrelation function of a stationary centered Gaussian
process. -/
theorem r_even (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) : r (-t) = r t := by
  have h1 := hX.cov_sub t 0; have h2 := hX.cov_sub 0 t
  simp only [zero_sub, sub_zero] at h1 h2; rw [← h1, ← h2]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (X t ω) (X 0 ω))

/-- Oddness `deriv r (-t) = -deriv r t` of the first derivative of `r`. -/
theorem deriv_r_odd (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    deriv r (-t) = -deriv r t := by
  have h := congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext (r_even hX))
  rw [deriv_comp_neg] at h; linarith

/-- Vanishing at the origin `deriv r 0 = 0` of the first derivative of `r`. -/
theorem deriv_r_zero (hX : IsStationaryCenteredGaussianProcess X P r) : deriv r 0 = 0 := by
  have h := deriv_r_odd hX 0; rw [neg_zero] at h; linarith

/-- Evenness `deriv^[2] r (-t) = deriv^[2] r t` of the second derivative of `r`. -/
theorem deriv2_r_even (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    deriv^[2] r (-t) = deriv^[2] r t := by
  change deriv (deriv r) (-t) = deriv (deriv r) t
  have h := congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext (deriv_r_odd hX))
  rw [deriv_comp_neg] at h; change -deriv (deriv r) (-t) = deriv (-deriv r) t at h
  rw [deriv.neg] at h; linarith

end StationaryBasic

/-- Stationary two-argument covariance kernel `statKernel r s t = r (t - s)`. -/
def statKernel (r : ℝ → ℝ) (s t : ℝ) : ℝ := r (t - s)

/-- Unfolding equation for `statKernel`. -/
theorem statKernel_def (r : ℝ → ℝ) : statKernel r = fun s t ↦ r (t - s) := by rfl

@[simp, grind =]
theorem statKernel_apply (r : ℝ → ℝ) (s t : ℝ) : statKernel r s t = r (t - s) := by rfl

/-- Symmetry `statKernel r s t = statKernel r t s` for an even autocorrelation `r`. -/
theorem statKernel_symm {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r) (s t : ℝ) :
    statKernel r s t = statKernel r t s := by
  simp only [statKernel_apply]; rw [← r_even hX (t - s), neg_sub]

/-- If `r` is `C²`, then the uncurried stationary kernel `(s, t) ↦ r (t - s)` is `C²` on
`ℝ × ℝ`. -/
theorem contDiff_statKernel {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r) :
    ContDiff ℝ 2 (Function.uncurry (statKernel r)) :=
  hr_smooth.comp (contDiff_snd.sub contDiff_fst)

/-- First partial derivative `r10` of `statKernel r`. -/
@[simp, grind =]
theorem r10_statKernel (r : ℝ → ℝ) (s t : ℝ) : r10 (statKernel r) s t = -deriv r (t - s) := by
  rw [r10_def]; exact deriv_comp_const_sub r t s

/-- Second partial derivative `r01` of `statKernel r`. -/
@[simp, grind =]
theorem r01_statKernel (r : ℝ → ℝ) (s t : ℝ) : r01 (statKernel r) s t = deriv r (t - s) := by
  rw [r01_def]; exact deriv_comp_sub_const r s t

/-- Mixed second partial derivative `r11` of `statKernel r`. -/
@[simp, grind =]
theorem r11_statKernel (r : ℝ → ℝ) (s t : ℝ) : r11 (statKernel r) s t = -deriv^[2] r (t - s) := by
  rw [r11_def]; simp_rw [statKernel_apply, deriv_comp_sub_const]
  exact deriv_comp_const_sub (deriv r) t s

/-! ### 2. Bochner Spectral Representation and Curvature Bounds -/

private lemma contDiff_r_props {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r) :
    Differentiable ℝ r ∧ Differentiable ℝ (deriv r) ∧ Continuous (deriv^[2] r) := by
  have hdr_cd : ContDiff ℝ 1 (deriv r) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) r from hr_smooth)).2.2
  refine ⟨hr_smooth.differentiable (by norm_num), hdr_cd.differentiable one_ne_zero, ?_⟩
  simpa [iteratedDeriv_eq_iterate] using hr_smooth.continuous_iteratedDeriv' 2

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (x / 2 + x / 2) := by ring_nf
  have h2 := Real.cos_sq_add_sin_sq (x / 2); rw [h1, Real.cos_add]; nlinarith

section SpectralMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

private lemma isPositiveDefiniteSub_r_complex (hX : IsStationaryCenteredGaussianProcess X P r) :
    TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ (r t : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ X (v i) ω * X (v j) ω) P :=
    fun i j ↦
      ((hX.isGaussianProcess.hasGaussianLaw_eval (v i)).memLp_two).integrable_mul
        ((hX.isGaussianProcess.hasGaussianLaw_eval (v j)).memLp_two)
  have hcov : ∀ i j : Fin n, (r (v i - v j) : ℂ) =
      ∫ ω, ((X (v i) ω * X (v j) ω : ℝ) : ℂ) ∂P := fun i j ↦ by
    rw [← r_even hX (v i - v j), neg_sub, ← hX.cov_sub (v i) (v j), integral_complex_ofReal]
  simp_rw [hcov]
  have hsum : ∀ ω : Ω, (∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * ((X (v i) ω * X (v j) ω : ℝ) : ℂ)) =
      ((Complex.normSq (∑ i : Fin n, c i * (X (v i) ω : ℂ)) : ℝ) : ℂ) := fun ω ↦ by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.ofReal_mul, map_mul, Complex.conj_ofReal]; ring
  have hint_c : ∀ i j : Fin n,
      Integrable (fun ω ↦ c i * conj (c j) * ((X (v i) ω * X (v j) ω : ℝ) : ℂ)) P :=
    fun i j ↦ (Complex.ofRealCLM.integrable_comp (hint_ij i j)).const_mul _
  calc ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * ∫ ω, ((X (v i) ω * X (v j) ω : ℝ) : ℂ) ∂P
      = ∑ i : Fin n, ∑ j : Fin n,
          ∫ ω, c i * conj (c j) * ((X (v i) ω * X (v j) ω : ℝ) : ℂ) ∂P := by
        simp_rw [integral_const_mul]
    _ = ∑ i : Fin n, ∫ ω, ∑ j : Fin n,
          c i * conj (c j) * ((X (v i) ω * X (v j) ω : ℝ) : ℂ) ∂P :=
        Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_c i j).symm
    _ = ∫ ω, ∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * ((X (v i) ω * X (v j) ω : ℝ) : ℂ) ∂P :=
        (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hint_c i j).symm
    _ = ((∫ ω, Complex.normSq (∑ i : Fin n, c i * (X (v i) ω : ℂ)) ∂P : ℝ) : ℂ) := by
        rw [integral_congr_ae (Eventually.of_forall hsum), integral_complex_ofReal]
    _ ≥ 0 := Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ Complex.normSq_nonneg _)

/-- Positive-semidefiniteness of the complexified subtraction kernel `(a, b) ↦ (r (a - b) : ℂ)` of
a stationary centered Gaussian process. -/
theorem posSemidef_statKernel_complex (hX : IsStationaryCenteredGaussianProcess X P r) :
    Matrix.PosSemidef (fun a b : ℝ ↦ ((r (a - b) : ℝ) : ℂ)) :=
  (isPositiveDefiniteSub_r_complex hX).posSemidef

private lemma tendsto_second_diff_r_zero (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) :
    Tendsto (fun n : ℕ ↦ 2 * (r 0 - r (((n : ℝ) + 1)⁻¹)) / (((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (𝓝 (-deriv^[2] r 0)) := by
  obtain ⟨hr_diff, hdr_diff, hd2r_cont⟩ := contDiff_r_props hr_smooth
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hd2r_cont.continuousAt (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun n hn ↦ ?_⟩
  let x : ℝ := ((n : ℝ) + 1)⁻¹; have hx_pos : 0 < x := by positivity
  have hx_lt : x < δ := by
    have hgt : 1 / δ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    rw [div_lt_iff₀ hδ_pos] at hgt
    exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
  have hdr_sub : ∀ s ∈ Set.Icc 0 x, |deriv r s - deriv^[2] r 0 * s| ≤ (ε / 4) * s := by
    intro s hs
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun v ↦ deriv r v - deriv^[2] r 0 * v)
          (deriv^[2] r u - deriv^[2] r 0) u := fun u _ ↦ by
      have h1 : HasDerivAt (deriv r) (deriv^[2] r u) u := (hdr_diff u).hasDerivAt
      have h2 : HasDerivAt (fun v ↦ deriv^[2] r 0 * v) (deriv^[2] r 0 * 1) u :=
        (hasDerivAt_id u).const_mul (deriv^[2] r 0)
      convert h1.sub h2 using 1; ring
    have hftc1 : ∫ u in (0 : ℝ)..s, (deriv^[2] r u - deriv^[2] r 0) =
        deriv r s - deriv^[2] r 0 * s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hd2r_cont.sub continuous_const).intervalIntegrable 0 s)]
      simp [deriv_r_zero hX]
    rw [← hftc1, ← Real.norm_eq_abs]
    have hbound : ∀ u ∈ Set.Ioc 0 s, ‖deriv^[2] r u - deriv^[2] r 0‖ ≤ ε / 4 := fun u hu ↦ by
      have hu_lt : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact (hu.2.trans hs.2).trans_lt hx_lt
      exact (hδ hu_lt).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u ↦ deriv^[2] r u - deriv^[2] r 0) (a := 0) (b := s) (C := ε / 4)
      fun u hu ↦ hbound u (by rwa [Set.uIoc_of_le hs.1] at hu)
    simpa [abs_of_nonneg hs.1, mul_comm] using hle
  have hr_sub : |(r 0 - r x) - (-deriv^[2] r 0) * (x ^ 2 / 2)| ≤ (ε / 4) * x ^ 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun v ↦ (r 0 - r v) - (-deriv^[2] r 0) * (v ^ 2 / 2))
          (-deriv r s - (-deriv^[2] r 0) * s) s := fun s _ ↦ by
      have hp : HasDerivAt (fun v : ℝ ↦ (-deriv^[2] r 0) * (v ^ 2 / 2))
          ((-deriv^[2] r 0) * s) s := by
        convert (((hasDerivAt_pow 2 s).div_const 2).const_mul (-deriv^[2] r 0)) using 1; ring
      convert ((hasDerivAt_const s (r 0)).sub (hr_diff s).hasDerivAt).sub hp using 1; ring
    have hftc2 : ∫ s in (0 : ℝ)..x, (-deriv r s - (-deriv^[2] r 0) * s) =
        ((r 0 - r x) - (-deriv^[2] r 0) * (x ^ 2 / 2)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hdr_diff.continuous.neg.sub (continuous_const.mul continuous_id)).intervalIntegrable
          0 x)]
      ring
    rw [← hftc2, ← Real.norm_eq_abs]
    have hbound2 : ∀ s ∈ Set.Ioc 0 x, ‖-deriv r s - (-deriv^[2] r 0) * s‖ ≤ (ε / 4) * x :=
      fun s hs ↦ by
        rw [Real.norm_eq_abs,
          show -deriv r s - (-deriv^[2] r 0) * s = -(deriv r s - deriv^[2] r 0 * s) by ring,
          abs_neg]
        exact (hdr_sub s ⟨hs.1.le, hs.2⟩).trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ -deriv r s - (-deriv^[2] r 0) * s) (a := 0) (b := x) (C := (ε / 4) * x)
      fun s hs ↦ hbound2 s (by rwa [Set.uIoc_of_le hx_pos.le] at hs)
    simpa [abs_of_pos hx_pos, sq, mul_assoc] using hle
  rw [Real.dist_eq, show 2 * (r 0 - r x) / x ^ 2 - -deriv^[2] r 0 =
    2 * ((r 0 - r x) - (-deriv^[2] r 0) * (x ^ 2 / 2)) / x ^ 2 by field_simp [hx_pos.ne'],
    abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hx_pos),
    div_lt_iff₀ (sq_pos_of_pos hx_pos)]
  nlinarith [mul_pos hε (sq_pos_of_pos hx_pos)]

/-- **Bochner cosine spectral representation and spectral derivative formulas** for a `C²`
stationary centered Gaussian process: there exists a finite Borel measure `F` on `ℝ` representing
`r`, `deriv r`, and `deriv^[2] r` with `Integrable (fun ω ↦ ω ^ 2) F`, and `F` is atomless whenever
`r t → 0` as `t → +∞`. -/
theorem exists_spectralMeasure (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) :
    ∃ F : Measure ℝ, IsFiniteMeasure F ∧
      (∀ t, r t = ∫ ω, Real.cos (ω * t) ∂F) ∧
      Integrable (fun ω ↦ ω ^ 2) F ∧
      (∀ t, deriv r t = -∫ ω, ω * Real.sin (ω * t) ∂F) ∧
      (∀ t, deriv^[2] r t = -∫ ω, ω ^ 2 * Real.cos (ω * t) ∂F) ∧
      (Tendsto r atTop (𝓝 0) → ∀ ω₀ : ℝ, F {ω₀} = 0) := by
  let Fc : ℝ → ℂ := fun t ↦ (r t : ℂ)
  have hFc_cont : Continuous Fc := Complex.continuous_ofReal.comp hr_smooth.continuous
  have hFc_pd : TauCeti.IsPositiveDefiniteSub Fc := isPositiveDefiniteSub_r_complex hX
  let μ : Measure ℝ := TauCeti.bochnerMeasure Fc; let φ : ℝ → ℝ := fun q ↦ 2 * Real.pi * q
  have hφ_meas : Measurable φ := measurable_const.mul measurable_id
  let F : Measure ℝ := μ.map φ; have hF_fin : IsFiniteMeasure F := Measure.isFiniteMeasure_map μ φ
  have hr_rep : ∀ t : ℝ, r t = ∫ ω, Real.cos (ω * t) ∂F := fun t ↦ by
    have hre : r t = (∫ q, TauCeti.fourierAtom t q ∂μ).re := by
      simpa [Fc] using congrArg Complex.re
        (TauCeti.integral_fourierAtom_bochnerMeasure hFc_cont hFc_pd t).symm
    rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (TauCeti.integrable_fourierAtom μ t),
      integral_map hφ_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp only [Complex.reCLM_apply, TauCeti.fourierAtom_apply, φ]
    have hexp : (-2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ q t : ℝ) : ℂ)) =
        ((-(2 * Real.pi * q * t) : ℝ) : ℂ) * Complex.I := by
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hω2_int : Integrable (fun ω ↦ ω ^ 2) F := by
    let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹; have hh_pos : ∀ n, 0 < h n := fun n ↦ by positivity
    have hh_lim : Tendsto h atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let g : ℕ → ℝ → ℝ := fun n ω ↦ 2 * (1 - Real.cos (ω * h n)) / (h n) ^ 2
    have hg_sinc : ∀ n ω, g n ω = ω ^ 2 * Real.sinc (ω * h n / 2) ^ 2 := fun n ω ↦ by
      dsimp only [g]; rw [one_sub_cos_eq (ω * h n)]
      by_cases hω : ω = 0
      · simp [hω]
      · have hne : ω * h n / 2 ≠ 0 := div_ne_zero (mul_ne_zero hω (hh_pos n).ne') two_ne_zero
        rw [Real.sinc_apply, ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim]
        field_simp [(hh_pos n).ne', hω]
    have hg_int : ∀ n, Integrable (g n) F := fun n ↦ by
      have hc : Integrable (fun ω ↦ Real.cos (ω * h n)) F :=
        (integrable_const 1).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      exact (((integrable_const 1).sub hc).const_mul 2).div_const _
    have hg_int_val : ∀ n, ∫ ω, g n ω ∂F = 2 * (r 0 - r (h n)) / (h n) ^ 2 := fun n ↦ by
      have hc2 : Integrable (fun ω ↦ Real.cos (ω * h n)) F :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop)
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      dsimp only [g]
      rw [integral_div, integral_const_mul, integral_sub (integrable_const 1) hc2,
        hr_rep 0, hr_rep (h n)]
      simp
    obtain ⟨B, hB⟩ := (tendsto_second_diff_r_zero hX hr_smooth).bddAbove_range
    have hlint_le : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂F ≤ ENNReal.ofReal B := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (Eventually.of_forall fun ω ↦
          div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
            (sq_nonneg _)),
        hg_int_val n]
      exact ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩)
    have hlim_pt : ∀ ω, Tendsto (fun n ↦ ENNReal.ofReal (g n ω)) atTop
        (𝓝 (ENNReal.ofReal (ω ^ 2))) := fun ω ↦ by
      simp_rw [hg_sinc]
      have hs : Tendsto (fun n ↦ Real.sinc (ω * h n / 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n ↦ ω * h n / 2) atTop (𝓝 0) := by
          simpa using (hh_lim.const_mul ω).div_const 2
        simpa [Function.comp_def, Real.sinc_zero] using
          Real.continuous_sinc.continuousAt.tendsto.comp h0
      have hreal : Tendsto (fun n ↦ ω ^ 2 * Real.sinc (ω * h n / 2) ^ 2) atTop (𝓝 (ω ^ 2)) := by
        simpa using (hs.pow 2).const_mul (ω ^ 2)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hfatou : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂F ≤ ENNReal.ofReal B :=
      ((lintegral_mono fun ω ↦ (hlim_pt ω).liminf_eq.ge).trans
        (lintegral_liminf_le fun n ↦ by fun_prop)).trans
        (liminf_le_of_frequently_le (Eventually.of_forall hlint_le).frequently)
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm,
      show (fun ω : ℝ ↦ ENNReal.ofReal ‖ω ^ 2‖) = fun ω ↦ ENNReal.ofReal (ω ^ 2) from
        funext fun ω ↦ congrArg ENNReal.ofReal (Real.norm_of_nonneg (sq_nonneg ω))]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hω_int : Integrable (fun ω : ℝ ↦ 1 + ω ^ 2) F := (integrable_const 1).add hω2_int
  have habs_ω_le : ∀ ω : ℝ, |ω| ≤ 1 + ω ^ 2 := fun ω ↦ by nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]
  have hdr_rep : ∀ t : ℝ, HasDerivAt r (-∫ ω, ω * Real.sin (ω * t) ∂F) t := fun t ↦ by
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := F) (x₀ := t)
      (F := fun x ω ↦ Real.cos (ω * x)) (F' := fun x ω ↦ -(ω * Real.sin (ω * x)))
      (s := Set.univ) Filter.univ_mem (Eventually.of_forall fun x ↦ by fun_prop)
      ((integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
      (by fun_prop) (Eventually.of_forall fun ω x _ ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sin_le_one _)).trans (habs_ω_le ω))
      hω_int (Eventually.of_forall fun ω x _ ↦ by
        simpa [mul_comm, neg_mul] using ((hasDerivAt_id x).const_mul ω).cos)
    have hd := hparam.2
    rw [show (fun x ↦ ∫ ω, Real.cos (ω * x) ∂F) = r from funext fun x ↦ (hr_rep x).symm,
      integral_neg] at hd
    exact hd
  have hdr_eq : ∀ t : ℝ, deriv r t = -∫ ω, ω * Real.sin (ω * t) ∂F := fun t ↦ (hdr_rep t).deriv
  have hd2r_eq : ∀ t : ℝ, deriv^[2] r t = -∫ ω, ω ^ 2 * Real.cos (ω * t) ∂F := fun t ↦ by
    change deriv (deriv r) t = _
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := F) (x₀ := t)
      (F := fun x ω ↦ -(ω * Real.sin (ω * x))) (F' := fun x ω ↦ -(ω ^ 2 * Real.cos (ω * x)))
      (s := Set.univ) Filter.univ_mem (Eventually.of_forall fun x ↦ by fun_prop)
      (hω_int.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sin_le_one _)).trans
          (habs_ω_le ω)))
      (by fun_prop) (Eventually.of_forall fun ω x _ ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ω)]
        exact mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _))
      hω2_int (Eventually.of_forall fun ω x _ ↦ by
        have hx : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
        have hsin : HasDerivAt (fun y : ℝ ↦ -(ω * Real.sin (ω * y)))
            (-(ω * (Real.cos (ω * x) * ω))) x := ((hx.sin).const_mul ω).neg
        convert hsin using 1; ring)
    have hd := hparam.2
    rw [show (fun x ↦ ∫ ω, -(ω * Real.sin (ω * x)) ∂F) = deriv r from
        funext fun x ↦ by rw [hdr_eq x, integral_neg], integral_neg] at hd
    exact hd.deriv
  refine ⟨F, hF_fin, hr_rep, hω2_int, hdr_eq, hd2r_eq, fun hlim ω₀ ↦ ?_⟩
  have hFc_lim : Tendsto Fc (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    have htop : Tendsto Fc atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).trans (by simp)
    have hbot : Tendsto Fc atBot (𝓝 0) := by
      have hev : Fc = fun t ↦ Fc (-t) := funext fun t ↦ by simp [Fc, r_even hX]
      rw [hev]; exact htop.comp Filter.tendsto_neg_atBot_atTop
    exact ⟨hbot, htop⟩
  have hnull : NullSingletonClass μ :=
    TauCeti.nullSingletonClass_bochnerMeasure_of_tendsto_cocompact hFc_cont hFc_pd hFc_lim
  rw [Measure.map_apply hφ_meas (measurableSet_singleton ω₀),
    show φ ⁻¹' {ω₀} = {(2 * Real.pi)⁻¹ * ω₀} from by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, φ]
      exact ⟨fun hq ↦ by rw [← hq, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)],
        fun hq ↦ by rw [hq, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]⟩]
  exact measure_singleton _

/-- Strict positivity `0 < -deriv^[2] r 0` of the curvature at the origin for a `C²` stationary
centered Gaussian process with `0 < r 0` and `|r t| < r 0` for `t ≠ 0`. -/
theorem neg_deriv2_r_zero_pos (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ t ≠ 0, |r t| < r 0) :
    0 < -deriv^[2] r 0 := by
  obtain ⟨F, _, hr_rep, hω2_int, _, hd2r_eq, _⟩ := exists_spectralMeasure hX hr_smooth
  have hnn : 0 ≤ -deriv^[2] r 0 := by
    rw [hd2r_eq 0, neg_neg]; exact integral_nonneg fun ω ↦ by simp [sq_nonneg ω]
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso
    have hint0 : ∫ ω, ω ^ 2 ∂F = 0 := by
      have := hzero.symm
      rwa [hd2r_eq 0, neg_neg, show (fun ω : ℝ ↦ ω ^ 2 * Real.cos (ω * 0)) = fun ω ↦ ω ^ 2 by
        ext ω; simp] at this
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ sq_nonneg ω) hω2_int).mp hint0
    have hr1 : r 1 = r 0 := by
      rw [hr_rep 1, hr_rep 0]
      exact integral_congr_ae (hae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω])
    have hlt := hr_lt 1 one_ne_zero; rw [hr1, abs_of_pos hr_pos] at hlt; exact lt_irrefl _ hlt
  · exact hpos

/-- Uniform second-derivative bound `|deriv^[2] r t| ≤ -deriv^[2] r 0`. -/
theorem abs_deriv2_r_le (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (t : ℝ) : |deriv^[2] r t| ≤ -deriv^[2] r 0 := by
  obtain ⟨F, _, _, hω2_int, _, hd2r_eq, _⟩ := exists_spectralMeasure hX hr_smooth
  rw [hd2r_eq t, hd2r_eq 0, abs_neg, neg_neg]
  calc |∫ ω, ω ^ 2 * Real.cos (ω * t) ∂F|
      ≤ ∫ ω, |ω ^ 2 * Real.cos (ω * t)| ∂F := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ω ^ 2 * Real.cos (ω * 0) ∂F := by
        refine integral_mono (hω2_int.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg ω)]
          exact mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _)))
          (by simpa using hω2_int) fun ω ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ω), mul_zero, Real.cos_zero, mul_one]
        exact mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _)

/-- Nonnegativity `0 ≤ deriv^[2] r t - deriv^[2] r 0` for all `t : ℝ`. -/
theorem sub_deriv2_r_zero_nonneg (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (t : ℝ) : 0 ≤ deriv^[2] r t - deriv^[2] r 0 := by
  linarith [(abs_le.mp (abs_deriv2_r_le hX hr_smooth t)).1]

/-- Uniform continuity of `r` on `ℝ`. -/
theorem uniformContinuous_r (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) : UniformContinuous r :=
  Complex.reCLM.uniformContinuous.comp
    ((isPositiveDefiniteSub_r_complex hX).uniformContinuous_of_continuousAt_zero
      (Complex.continuous_ofReal.comp hr_smooth.continuous).continuousAt)

/-- Uniform continuity of `deriv r` on `ℝ`. -/
theorem uniformContinuous_deriv_r (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) : UniformContinuous (deriv r) := by
  obtain ⟨_, hdr_diff, _⟩ := contDiff_r_props hr_smooth
  have hnn : 0 ≤ -deriv^[2] r 0 :=
    (abs_nonneg (deriv^[2] r 0)).trans (abs_deriv2_r_le hX hr_smooth 0)
  refine (lipschitzWith_of_nnNorm_deriv_le (C := (-deriv^[2] r 0).toNNReal)
    hdr_diff fun t ↦ ?_).uniformContinuous
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hnn, Real.norm_eq_abs]
  exact abs_deriv2_r_le hX hr_smooth t

/-- Uniform continuity of `deriv^[2] r` on `ℝ`. -/
theorem uniformContinuous_deriv2_r (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) : UniformContinuous (deriv^[2] r) := by
  obtain ⟨_, _, hd2r_cont⟩ := contDiff_r_props hr_smooth
  obtain ⟨F, _, _, hω2_int, _, hd2r_eq, _⟩ := exists_spectralMeasure hX hr_smooth
  have hq0_nn : 0 ≤ -deriv^[2] r 0 :=
    (abs_nonneg (deriv^[2] r 0)).trans (abs_deriv2_r_le hX hr_smooth 0)
  have hcs_diff : ∀ x y : ℝ, (deriv^[2] r x - deriv^[2] r y) ^ 2 ≤
      2 * (-deriv^[2] r 0) * (deriv^[2] r (x - y) - deriv^[2] r 0) := fun x y ↦ by
    have hcos_int : ∀ z, Integrable (fun ω ↦ ω ^ 2 * Real.cos (ω * z)) F := fun z ↦
      hω2_int.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ω)]
        exact mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _))
    have hdiff_eq : deriv^[2] r x - deriv^[2] r y =
        ∫ ω, ω * (ω * (Real.cos (ω * y) - Real.cos (ω * x))) ∂F := by
      rw [hd2r_eq x, hd2r_eq y,
        show -∫ ω, ω ^ 2 * Real.cos (ω * x) ∂F - -∫ ω, ω ^ 2 * Real.cos (ω * y) ∂F =
          ∫ ω, ω ^ 2 * Real.cos (ω * y) ∂F - ∫ ω, ω ^ 2 * Real.cos (ω * x) ∂F by ring,
        ← integral_sub (hcos_int y) (hcos_int x)]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    have hf_lp : MemLp (fun ω : ℝ ↦ ω) 2 F :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hω2_int
    have hg_sq_le : ∀ ω : ℝ, (ω * (Real.cos (ω * y) - Real.cos (ω * x))) ^ 2 ≤
        2 * ω ^ 2 * (1 - Real.cos (ω * (x - y))) := fun ω ↦ by
      have htrig : (Real.cos (ω * y) - Real.cos (ω * x)) ^ 2 ≤
          2 * (1 - Real.cos (ω * (x - y))) := by
        rw [show ω * (x - y) = ω * x - ω * y by ring, Real.cos_sub]
        nlinarith [Real.cos_sq_add_sin_sq (ω * x), Real.cos_sq_add_sin_sq (ω * y),
          sq_nonneg (Real.sin (ω * x) - Real.sin (ω * y))]
      calc (ω * (Real.cos (ω * y) - Real.cos (ω * x))) ^ 2
          = ω ^ 2 * (Real.cos (ω * y) - Real.cos (ω * x)) ^ 2 := by ring
        _ ≤ ω ^ 2 * (2 * (1 - Real.cos (ω * (x - y)))) :=
            mul_le_mul_of_nonneg_left htrig (sq_nonneg ω)
        _ = 2 * ω ^ 2 * (1 - Real.cos (ω * (x - y))) := by ring
    have hdom_int : Integrable (fun ω ↦ 2 * ω ^ 2 * (1 - Real.cos (ω * (x - y)))) F :=
      (hω2_int.const_mul 4).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
        have h0 : 0 ≤ 1 - Real.cos (ω * (x - y)) := sub_nonneg.mpr (Real.cos_le_one _)
        have h2 : 1 - Real.cos (ω * (x - y)) ≤ 2 := by
          linarith [(abs_le.mp (Real.abs_cos_le_one (ω * (x - y)))).1]
        rw [Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg ω])
    have hg_lp : MemLp (fun ω : ℝ ↦ ω * (Real.cos (ω * y) - Real.cos (ω * x))) 2 F :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hdom_int.mono' (by fun_prop)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_sq_le ω))
    have hf_val : ∫ ω, ω ^ 2 ∂F = -deriv^[2] r 0 := by
      rw [hd2r_eq 0, neg_neg]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
    have hle := integral_mono ((memLp_two_iff_integrable_sq hg_lp.aestronglyMeasurable).mp hg_lp)
      hdom_int hg_sq_le
    have hrhs : ∫ ω, 2 * ω ^ 2 * (1 - Real.cos (ω * (x - y))) ∂F =
        2 * (deriv^[2] r (x - y) - deriv^[2] r 0) := by
      rw [show (fun ω ↦ 2 * ω ^ 2 * (1 - Real.cos (ω * (x - y)))) =
          fun ω ↦ 2 * (ω ^ 2 - ω ^ 2 * Real.cos (ω * (x - y))) from
          funext fun ω ↦ by ring,
        integral_const_mul, integral_sub hω2_int (hcos_int (x - y)), hf_val, hd2r_eq (x - y)]
      ring
    rw [hdiff_eq]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp
    rw [hf_val] at hcs; exact hcs.trans (by nlinarith)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let M : ℝ := 2 * (-deriv^[2] r 0) + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hd2r_cont.continuousAt (ε ^ 2 / (2 * M)) (by positivity)
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  have hd : dist (x - y) 0 < δ := by simpa [Real.dist_eq] using hxy
  have hlt := hδ hd
  rw [Real.dist_eq, abs_of_nonneg (sub_deriv2_r_zero_nonneg hX hr_smooth (x - y))] at hlt
  have hsq : (deriv^[2] r x - deriv^[2] r y) ^ 2 < ε ^ 2 := by
    have h1 := hcs_diff x y
    have h2 : 2 * (-deriv^[2] r 0) * (deriv^[2] r (x - y) - deriv^[2] r 0) ≤
        M * (deriv^[2] r (x - y) - deriv^[2] r 0) :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
        (sub_deriv2_r_zero_nonneg hX hr_smooth (x - y))
    have h3 : M * (deriv^[2] r (x - y) - deriv^[2] r 0) < ε ^ 2 / 2 := by
      calc M * (deriv^[2] r (x - y) - deriv^[2] r 0) < M * (ε ^ 2 / (2 * M)) :=
            mul_lt_mul_of_pos_left hlt hM_pos
        _ = ε ^ 2 / 2 := by field_simp [hM_pos.ne']
    nlinarith [sq_pos_of_pos hε]
  rw [Real.dist_eq]; exact abs_lt_of_sq_lt_sq hsq hε.le

end SpectralMeasure

/-! ### 3. Stationary `2 × 2` and `4 × 4` 1-Jet Covariance Matrices -/

/-- Stationary single-time 1-jet `2 × 2` covariance matrix `Σ_P = diag(r(0), -r''(0))`. -/
def covMatP (r : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -deriv^[2] r 0

theorem covMatP_def (r : ℝ → ℝ) : covMatP r = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -deriv^[2] r 0 := by rfl

@[simp, grind =] theorem covMatP_zero_zero (r : ℝ → ℝ) : covMatP r 0 0 = r 0 := by rfl
@[simp, grind =] theorem covMatP_zero_one (r : ℝ → ℝ) : covMatP r 0 1 = 0 := by rfl
@[simp, grind =] theorem covMatP_one_zero (r : ℝ → ℝ) : covMatP r 1 0 = 0 := by rfl
@[simp, grind =] theorem covMatP_one_one (r : ℝ → ℝ) : covMatP r 1 1 = -deriv^[2] r 0 := by rfl

/-- For a stationary centered Gaussian process, `kacCovPair (statKernel r) s` equals
`covMatP r`. -/
theorem kacCovPair_statKernel_eq {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r) (s : ℝ) :
    kacCovPair (statKernel r) s = covMatP r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [deriv_r_zero hX]

/-- Determinant of `covMatP r`. -/
theorem det_covMatP (r : ℝ → ℝ) : (covMatP r).det = r 0 * (-deriv^[2] r 0) := by
  rw [Matrix.det_fin_two]; simp

/-- Positive-definiteness of `covMatP r` whenever `0 < r 0` and `0 < -deriv^[2] r 0`. -/
theorem posDef_covMatP {r : ℝ → ℝ} (hr_pos : 0 < r 0) (hq_pos : 0 < -deriv^[2] r 0) :
    (covMatP r).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
  have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
  rw [show star v ⬝ᵥ (covMatP r *ᵥ v) = r 0 * v 0 ^ 2 + (-deriv^[2] r 0) * v 1 ^ 2 from by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  rcases hv_ne with hv0 | hv1
  · exact add_pos_of_pos_of_nonneg (mul_pos hr_pos (sq_pos_of_ne_zero hv0))
      (mul_nonneg hq_pos.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hr_pos.le (sq_nonneg _))
      (mul_pos hq_pos (sq_pos_of_ne_zero hv1))

/-- Stationary two-time 1-jet `4 × 4` covariance matrix `Σ_Q(t) = kacCovQuad (statKernel r) 0 t`. -/
def covMatQ (r : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  kacCovQuad (statKernel r) 0 t

theorem covMatQ_def (r : ℝ → ℝ) (t : ℝ) : covMatQ r t = kacCovQuad (statKernel r) 0 t := by rfl

/-- Entry-wise unfolding equation for `covMatQ`. -/
theorem covMatQ_apply (r : ℝ → ℝ) (t : ℝ) (a b : Fin 2 ⊕ Fin 2) :
    covMatQ r t a b = kacCovQuad (statKernel r) 0 t a b := by rfl

/-- Translation invariance of `kacCovQuad (statKernel r)` at `(s, s + t)`. -/
@[simp, grind =]
theorem kacCovQuad_statKernel_eq (r : ℝ → ℝ) (s t : ℝ) :
    kacCovQuad (statKernel r) s (s + t) = covMatQ r t := by
  ext α β; rcases α with i | i <;> rcases β with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [covMatQ_def, kacCovQuad_def, kacCovBlock11_def, kacCovBlock12_def, kacCovBlock22_def]

end Papers.arxiv_2605_25278
