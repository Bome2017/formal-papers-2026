module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13164.AsymptoticSpectrum
public import Papers.arxiv_2608_13164.FiniteDifference
public import Papers.arxiv_2608_13164.ImaginaryRootsRegimes
public import Papers.arxiv_2608_13164.ModeEvolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Small-Relaxation-Time Fourier Limit, Wave Speed, and Joint Non-Vacuity

This module formalizes Subsection III.A.3 (`sec:MCV-vs-F`), physical parameter limits (`Bi = 0`,
wave speed / arrival time), and concrete joint-nonvacuity benchmark realizations of Mátyás Szücs
and Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`), under standard Lean axioms:

* Small-relaxation-time limit `\hat{τ} → 0`: recovery of the classical Fourier transcendental
  equation `fourierTranscendental`, Fourier eigenvalues `fourierEigenvalue`, limiting
  biorthonormalization factor `tendsto_leftNormFactor_zero_tauHat` (plus the line 1355
  `\qNsc_n`-vs-`\tNsc_n` counterexamples `line1355_rightNormFactor_ne_limit` and
  `line1355_rightNormFactor_counterexample`), Carslaw--Jaeger homogeneous cooling mode equivalence
  `fourier_carslaw_jaeger_mode_eq`, and verification of the parabolic heat PDE and Robin boundary
  conditions (`fourierSolMode_solves_heat_eq`).
* Adiabatic self-adjoint limit (`rightBC_zero_iff_adjointBC_zero`) and dispersion-free thermal
  wave speed and arrival time (`mcvWaveSpeed`, `mcvArrivalTime`, `mcvWaveSpeed_mul_arrivalTime`).
* Joint non-vacuity realization (`benchmark_table1_joint_nonvacuity`) for the Table I / implicit
  Euler benchmark (`Bi = 1 / 5`, `\hat{τ} = 1`), exhibiting simultaneously a real root `ν₀`,
  empty purely imaginary spectrum, an infinite Rouché family of conjugate root pairs with full
  Kronecker-delta biorthonormality, dimensional and dimensionless solutions, and a strict
  energy-decaying `N = 100` implicit Euler matrix step, plus `benchmark_special_mode_nonempty`
  at `\hat{τ} = 1, Bi = 1`.

## Main declarations

* `Papers.arxiv_2608_13164.fourierTranscendental`, `fourierEigenvalue`, `fourierModeCoeffHom`,
  `fourierSolMode`
* `Papers.arxiv_2608_13164.tendsto_transcendentalEq_zero`, `fourierTranscendental_eq_zero_iff`,
  `fourierEigenvalue_eq_eigenvalueOfRoot`, `tendsto_leftNormFactor_zero_tauHat`,
  `line1355_rightNormFactor_ne_limit`, `line1355_rightNormFactor_counterexample`,
  `initialCoeff_hom_fourier_limit`, `fourier_carslaw_jaeger_mode_eq`,
  `fourierSolMode_solves_heat_eq`
* `Papers.arxiv_2608_13164.rightBC_zero_iff_adjointBC_zero`, `mcvWaveSpeed`,
  `mcvArrivalTime`, `mcvWaveSpeed_mul_arrivalTime`, `solvesDimensionlessMCV_re`
* `Papers.arxiv_2608_13164.benchmark_table1_joint_nonvacuity`,
  `Papers.arxiv_2608_13164.benchmark_special_mode_nonempty`

## Source correspondence

* `mcv-dual.tex`, Subsection III.A.1 (Table I, `N = 100` implicit Euler, lines 1143–1168)
* `mcv-dual.tex`, Subsection III.A.2 (`mcvWaveSpeed`, `mcvArrivalTime`, line 1257)
* `mcv-dual.tex`, Subsection III.A.3 (`sec:MCV-vs-F`, eqs. `eq:eig-eq-F`–`eq:c_n(0)-F`,
  lines 1330–1370)
* `mcv-dual.tex`, Section IV (adiabatic `Bi = 0` self-adjoint limit, line 1600)

## Formalization Notes

* **`mcv-dual.tex:1355` (`\qNsc_n` vs. `\tNsc_n`)**: Line 924 sets `N_n^{(S,\chi)} := 1` while
  `eq:MCV:norm-fac` (lines 926, 1066) defines `\tilde{N}_n^{(S,\chi)}` (`leftNormFactor`). In
  `sec:MCV-vs-F`, line 1355 omits the tilde and writes `N_n^{(S,\chi)}` on the left-hand side of
  the limiting expression `-2 Bi^2 / (tan^2 ν_n (1 + sin(2ν_n)/(2ν_n)))`. As proved in
  `line1355_rightNormFactor_ne_limit` and `line1355_rightNormFactor_counterexample`, this limit
  is strictly negative (and hence `≠ 1`) at every positive real Fourier root for `Bi > 0`; it is
  the limit of `\tilde{N}_n^{(S,\chi)}` (`tendsto_leftNormFactor_zero_tauHat`).
* Note also at `\hat{τ} = 0`, `transcendentalEq 0 Bi ν` factors as
  `Complex.sin ν * fourierTranscendental Bi ν`, reflecting the `sin ν` factor introduced in `ftp`.
-/

public section

namespace Papers.arxiv_2608_13164

open Filter Metric Set
open scoped Matrix Topology

/-! ### Small-relaxation-time Fourier limit (`sec:MCV-vs-F`) -/

/-- Classical Fourier transcendental root function `-ν \sin ν + \mathrm{Bi} \cos ν`
(`mcv-dual.tex`, eq. `eq:eig-eq-F`, line 1340). -/
@[nolint defsWithUnderscore]
noncomputable def fourierTranscendental (Bi : ℝ) (ν : ℂ) : ℂ :=
  -ν * Complex.sin ν + (Bi : ℂ) * Complex.cos ν

theorem fourierTranscendental_def (Bi : ℝ) :
    fourierTranscendental Bi = fun ν ↦ -ν * Complex.sin ν + (Bi : ℂ) * Complex.cos ν := by
  rfl

@[simp]
theorem fourierTranscendental_apply (Bi : ℝ) (ν : ℂ) :
    fourierTranscendental Bi ν = -ν * Complex.sin ν + (Bi : ℂ) * Complex.cos ν := by
  rfl

/-- Classical Fourier eigenvalue `-ν²` (`mcv-dual.tex`, eq. `eq:eig-val-F-1`, line 1350). -/
@[nolint defsWithUnderscore]
def fourierEigenvalue (ν : ℂ) : ℂ :=
  -ν ^ 2

theorem fourierEigenvalue_def : fourierEigenvalue = fun ν : ℂ ↦ -ν ^ 2 := by
  rfl

@[simp]
theorem fourierEigenvalue_apply (ν : ℂ) : fourierEigenvalue ν = -ν ^ 2 := by
  rfl

/-- Classical Fourier homogeneous-cooling mode amplitude `2 \sin ν / (ν + \sin ν \cos ν)`
(`mcv-dual.tex`, line 1364). -/
@[nolint defsWithUnderscore]
noncomputable def fourierModeCoeffHom (ν : ℂ) : ℂ :=
  2 * Complex.sin ν / (ν + Complex.sin ν * Complex.cos ν)

theorem fourierModeCoeffHom_def :
    fourierModeCoeffHom = fun ν ↦ 2 * Complex.sin ν / (ν + Complex.sin ν * Complex.cos ν) := by
  rfl

@[simp]
theorem fourierModeCoeffHom_apply (ν : ℂ) :
    fourierModeCoeffHom ν = 2 * Complex.sin ν / (ν + Complex.sin ν * Complex.cos ν) := by
  rfl

/-- Single Carslaw--Jaeger Fourier cooling mode
`(2 \sin ν / (ν + \sin ν \cos ν)) e^{-ν² t} \cos(ν x)` (`mcv-dual.tex`, line 1364). -/
@[nolint defsWithUnderscore]
noncomputable def fourierSolMode (ν : ℂ) (t x : ℝ) : ℂ :=
  fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.cos (ν * x)

theorem fourierSolMode_def (ν : ℂ) :
    fourierSolMode ν = fun t x : ℝ ↦
      fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.cos (ν * x) := by
  rfl

@[simp]
theorem fourierSolMode_apply (ν : ℂ) (t x : ℝ) :
    fourierSolMode ν t x =
      fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.cos (ν * x) := by
  rfl

/-- Exact `\hat{τ} = 0` factorization of `transcendentalEq 0 Bi ν` as
`Complex.sin ν * fourierTranscendental Bi ν`. -/
theorem transcendentalEq_zero_tauHat (Bi : ℝ) (ν : ℂ) :
    transcendentalEq 0 Bi ν = Complex.sin ν * fourierTranscendental Bi ν := by
  simp only [transcendentalEq_apply, fourierTranscendental_apply, Complex.ofReal_zero]
  ring

/-- Small-relaxation-time limit `\hat{τ} → 0` of `transcendentalEq \hat{τ} Bi ν`, converging to
`Complex.sin ν * fourierTranscendental Bi ν` (`mcv-dual.tex`, eq. `eq:eig-eq-F`). -/
theorem tendsto_transcendentalEq_zero (Bi : ℝ) (ν : ℂ) :
    Tendsto (fun τHat : ℝ ↦ transcendentalEq τHat Bi ν) (𝓝 0)
      (𝓝 (Complex.sin ν * fourierTranscendental Bi ν)) := by
  have hcont : Continuous fun τHat : ℝ ↦ transcendentalEq τHat Bi ν := by
    rw [show (fun τHat : ℝ ↦ transcendentalEq τHat Bi ν) = fun τHat : ℝ ↦
      -(Complex.sin ν ^ 2 + (τHat : ℂ) * (Bi : ℂ) ^ 2 * Complex.cos ν ^ 2) * ν +
        (Bi : ℂ) * Complex.sin ν * Complex.cos ν from
      funext fun τHat ↦ transcendentalEq_apply τHat Bi ν]
    fun_prop
  simpa only [transcendentalEq_zero_tauHat] using (hcont.continuousAt (x := (0 : ℝ))).tendsto

/-- Characterization of nonzero Fourier roots: `fourierTranscendental Bi ν = 0` iff
`cos ν ≠ 0`, `sin ν ≠ 0`, and `Bi / tan ν = ν` (`mcv-dual.tex`, eq. `eq:eig-eq-F`,
line 1340). -/
theorem fourierTranscendental_eq_zero_iff {Bi : ℝ} (hBi : Bi ≠ 0) {ν : ℂ} (hν : ν ≠ 0) :
    fourierTranscendental Bi ν = 0 ↔
      Complex.cos ν ≠ 0 ∧ Complex.sin ν ≠ 0 ∧ (Bi : ℂ) / Complex.tan ν = ν := by
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi
  constructor
  · intro hf
    rw [fourierTranscendental_apply] at hf
    have hcos : Complex.cos ν ≠ 0 := by
      intro h0
      have hs2 : Complex.sin ν ^ 2 = 1 := by
        linear_combination Complex.sin_sq_add_cos_sq ν - h0 * Complex.cos ν
      have hsin : Complex.sin ν ≠ 0 := fun hs ↦ by
        rw [hs, zero_pow two_ne_zero] at hs2; exact zero_ne_one hs2
      rw [h0, mul_zero, add_zero] at hf
      exact mul_ne_zero (neg_ne_zero.mpr hν) hsin hf
    have hsin : Complex.sin ν ≠ 0 := by
      intro h0
      have hc2 : Complex.cos ν ^ 2 = 1 := by
        linear_combination Complex.sin_sq_add_cos_sq ν - h0 * Complex.sin ν
      have hcos' : Complex.cos ν ≠ 0 := fun hc ↦ by
        rw [hc, zero_pow two_ne_zero] at hc2; exact zero_ne_one hc2
      rw [h0, mul_zero, zero_add] at hf
      exact mul_ne_zero hBic hcos' hf
    refine ⟨hcos, hsin, ?_⟩
    rw [Complex.tan_eq_sin_div_cos, div_div_eq_mul_div]
    field_simp
    linear_combination hf
  · rintro ⟨hcos, hsin, htan⟩
    rw [fourierTranscendental_apply]
    rw [Complex.tan_eq_sin_div_cos, div_div_eq_mul_div] at htan
    field_simp at htan
    linear_combination htan

/-- At any Fourier root `fourierTranscendental Bi ν = 0` (`Bi ≠ 0, ν ≠ 0`), the MCV eigenvalue
map `eigenvalueOfRoot Bi ν` coincides with `fourierEigenvalue ν = -ν²` (`eq:eig-val-F-1`,
line 1350). -/
theorem fourierEigenvalue_eq_eigenvalueOfRoot {Bi : ℝ} (hBi : Bi ≠ 0) {ν : ℂ} (hν : ν ≠ 0)
    (hf : fourierTranscendental Bi ν = 0) :
    fourierEigenvalue ν = eigenvalueOfRoot Bi ν := by
  obtain ⟨_, _, htan⟩ := (fourierTranscendental_eq_zero_iff hBi hν).mp hf
  rw [fourierEigenvalue_apply, eigenvalueOfRoot_apply]
  calc -ν ^ 2 = -((Bi : ℂ) / Complex.tan ν) * ν := by rw [htan]; ring
    _ = -(Bi : ℂ) * ν / Complex.tan ν := by ring

/-- Exact value of `leftNormDenom 0 Bi ν` (`mcv-dual.tex`, denominator of line 1355). -/
theorem leftNormDenom_zero_tauHat (Bi : ℝ) (ν : ℂ) :
    leftNormDenom 0 Bi ν = Complex.tan ν ^ 2 * (1 + Complex.sin (2 * ν) / (2 * ν)) := by
  simp only [leftNormDenom_def, Complex.ofReal_zero]
  ring

/-- Exact value of the left normalization factor `leftNormFactor 0 Bi ν` (`\tilde{N}_n^{(S,\chi)}`,
repaired from `\qNsc_n` at `mcv-dual.tex`, line 1355). -/
theorem leftNormFactor_zero_tauHat (Bi : ℝ) (ν : ℂ) :
    leftNormFactor 0 Bi ν =
      -(2 * (Bi : ℂ) ^ 2) / (Complex.tan ν ^ 2 * (1 + Complex.sin (2 * ν) / (2 * ν))) := by
  rw [leftNormFactor_def, leftNormDenom_zero_tauHat]

/-- Small-relaxation-time limit `\hat{τ} → 0` of `leftNormFactor \hat{τ} Bi ν`
(`\tilde{N}_n^{(S,\chi)}`) when `leftNormDenom 0 Bi ν ≠ 0` (`mcv-dual.tex`, line 1355). -/
theorem tendsto_leftNormFactor_zero_tauHat {Bi : ℝ} {ν : ℂ}
    (hden : leftNormDenom 0 Bi ν ≠ 0) :
    Tendsto (fun τHat : ℝ ↦ leftNormFactor τHat Bi ν) (𝓝 0)
      (𝓝 (-(2 * (Bi : ℂ) ^ 2) / (Complex.tan ν ^ 2 * (1 + Complex.sin (2 * ν) / (2 * ν))))) := by
  have hcont_den : Continuous fun τHat : ℝ ↦ leftNormDenom τHat Bi ν := by
    rw [show (fun τHat : ℝ ↦ leftNormDenom τHat Bi ν) = fun τHat : ℝ ↦
      (Complex.tan ν ^ 2 - (τHat : ℂ) * (Bi : ℂ) ^ 2) +
        (Complex.tan ν ^ 2 + (τHat : ℂ) * (Bi : ℂ) ^ 2) *
          (Complex.sin (2 * ν) / (2 * ν)) from
      funext fun τHat ↦ leftNormDenom_def τHat Bi ν]
    fun_prop
  have hcont_fac : ContinuousAt (fun τHat : ℝ ↦ leftNormFactor τHat Bi ν) 0 := by
    rw [show (fun τHat : ℝ ↦ leftNormFactor τHat Bi ν) = fun τHat : ℝ ↦
      -(2 * (Bi : ℂ) ^ 2) / leftNormDenom τHat Bi ν from
      funext fun τHat ↦ leftNormFactor_def τHat Bi ν]
    exact continuousAt_const.div hcont_den.continuousAt hden
  simpa only [leftNormFactor_zero_tauHat] using hcont_fac.tendsto

private theorem add_sin_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < y + Real.sin y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy (by linarith)
    linarith
  · linarith [Real.neg_one_le_sin y]

/-- Refutation of the missing tilde on `mcv-dual.tex:1355`: at any positive real root `ν > 0` of
`fourierTranscendental Bi ν = 0` (`Bi > 0`), the expression on the right-hand side of line 1355
is strictly negative (and hence `≠ 1 = N_n^{(S,\chi)}` fixed at line 924), because it evaluates the
left normalization limit `leftNormFactor 0 Bi ν` (`\tilde{N}_n^{(S,\chi)}`). -/
theorem line1355_rightNormFactor_ne_limit {Bi ν : ℝ} (hBi : 0 < Bi) (hν : 0 < ν)
    (hf : fourierTranscendental Bi (ν : ℂ) = 0) :
    Real.cos ν ≠ 0 ∧ Real.sin ν ≠ 0 ∧ Real.tan ν ≠ 0 ∧
      leftNormDenom 0 Bi (ν : ℂ) ≠ 0 ∧
      -(2 * Bi ^ 2) / (Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν))) < 0 ∧
      -(2 * Bi ^ 2) / (Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν))) ≠ 1 := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  obtain ⟨hcosc, hsinc, _⟩ := (fourierTranscendental_eq_zero_iff hBi.ne' hνc).mp hf
  have hcos : Real.cos ν ≠ 0 := fun h ↦ hcosc (by rw [← Complex.ofReal_cos, h, Complex.ofReal_zero])
  have hsin : Real.sin ν ≠ 0 := fun h ↦ hsinc (by rw [← Complex.ofReal_sin, h, Complex.ofReal_zero])
  have htan : Real.tan ν ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
  have hsum_pos : 0 < 1 + Real.sin (2 * ν) / (2 * ν) := by
    have h2ν : 0 < 2 * ν := by positivity
    rw [show 1 + Real.sin (2 * ν) / (2 * ν) = (2 * ν + Real.sin (2 * ν)) / (2 * ν) by field_simp]
    exact div_pos (add_sin_pos_of_pos h2ν) h2ν
  have hden_pos : 0 < Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν)) :=
    mul_pos (sq_pos_of_ne_zero htan) hsum_pos
  have hden_c : leftNormDenom 0 Bi (ν : ℂ) =
      ((Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν)) : ℝ) : ℂ) := by
    rw [leftNormDenom_zero_tauHat]
    rw [← Complex.ofReal_tan, show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hneg : -(2 * Bi ^ 2) / (Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν))) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hden_pos
  exact ⟨hcos, hsin, htan, by rw [hden_c, Complex.ofReal_ne_zero]; exact hden_pos.ne', hneg,
    by linarith⟩

/-- Explicit parameter-free counterexample to `mcv-dual.tex:1355` at `Bi = 1`: there exists a
positive real Fourier root `ν ∈ (0, π / 2)` where `fourierTranscendental 1 ν = 0` and the
line 1355 formula evaluates to a strictly negative value `≠ 1`. -/
theorem line1355_rightNormFactor_counterexample :
    ∃ ν : ℝ, 0 < ν ∧ ν < Real.pi / 2 ∧
      fourierTranscendental 1 (ν : ℂ) = 0 ∧
      -(2 * (1 : ℝ) ^ 2) / (Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν))) < 0 ∧
      -(2 * (1 : ℝ) ^ 2) / (Real.tan ν ^ 2 * (1 + Real.sin (2 * ν) / (2 * ν))) ≠ 1 := by
  let g : ℝ → ℝ := fun x ↦ Real.cos x - x * Real.sin x
  have hg_cont : ContinuousOn g (Icc 0 (Real.pi / 2)) :=
    (Real.continuous_cos.sub (continuous_id.mul Real.continuous_sin)).continuousOn
  have hg0 : 0 < g 0 := by simp [g]
  have hgpi : g (Real.pi / 2) < 0 := by
    simp only [g, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, zero_sub, neg_lt_zero]
    exact half_pos Real.pi_pos
  obtain ⟨ν, hν_mem, hν_eq⟩ :=
    intermediate_value_Ioo' (half_pos Real.pi_pos).le hg_cont ⟨hgpi, hg0⟩
  have hf : fourierTranscendental 1 (ν : ℂ) = 0 := by
    rw [fourierTranscendental_apply, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    have hre : (1 : ℂ) * ((Real.cos ν : ℝ) : ℂ) - (ν : ℂ) * ((Real.sin ν : ℝ) : ℂ) =
        ((g ν : ℝ) : ℂ) := by
      dsimp [g]; push_cast; ring
    calc -(ν : ℂ) * ((Real.sin ν : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ((Real.cos ν : ℝ) : ℂ)
        = (1 : ℂ) * ((Real.cos ν : ℝ) : ℂ) - (ν : ℂ) * ((Real.sin ν : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((g ν : ℝ) : ℂ) := hre
      _ = 0 := by rw [hν_eq, Complex.ofReal_zero]
  obtain ⟨_, _, _, _, hneg, hne⟩ := line1355_rightNormFactor_ne_limit zero_lt_one hν_mem.1 hf
  exact ⟨ν, hν_mem.1, hν_mem.2, hf, hneg, hne⟩

/-- Limiting homogeneous expansion coefficient at `\hat{τ} = 0`, matching both expressions in
`eq:c_n(0)-F` (`mcv-dual.tex`, line 1360). -/
theorem initialCoeff_hom_fourier_limit {Bi : ℝ} (hBi : Bi ≠ 0) {ν : ℂ} (hν : ν ≠ 0)
    (hf : fourierTranscendental Bi ν = 0) (hden : ν + Complex.sin ν * Complex.cos ν ≠ 0) :
    initialCoeff 0 Bi (star ν) homInitialTemp homInitialFlux =
        (Bi : ℂ) * (2 * Complex.cos ν / (ν + Complex.sin ν * Complex.cos ν)) ∧
      initialCoeff 0 Bi (star ν) homInitialTemp homInitialFlux = ν * fourierModeCoeffHom ν := by
  obtain ⟨hcos, hsin, _⟩ := (fourierTranscendental_eq_zero_iff hBi hν).mp hf
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi
  have htan : Complex.tan ν ≠ 0 := by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
  have h1 : initialCoeff 0 Bi (star ν) homInitialTemp homInitialFlux =
      (Bi : ℂ) * (2 * Complex.cos ν / (ν + Complex.sin ν * Complex.cos ν)) := by
    rw [initialCoeff_hom 0 hBi hν, leftNormFactor_zero_tauHat, Complex.sin_two_mul,
      Complex.tan_eq_sin_div_cos]
    field_simp
  have hfr : (Bi : ℂ) * Complex.cos ν = ν * Complex.sin ν := by
    rw [fourierTranscendental_apply] at hf
    linear_combination hf
  refine ⟨h1, ?_⟩
  rw [h1, fourierModeCoeffHom_apply]
  calc (Bi : ℂ) * (2 * Complex.cos ν / (ν + Complex.sin ν * Complex.cos ν))
      = 2 * ((Bi : ℂ) * Complex.cos ν) / (ν + Complex.sin ν * Complex.cos ν) := by ring
    _ = 2 * (ν * Complex.sin ν) / (ν + Complex.sin ν * Complex.cos ν) := by rw [hfr]
    _ = ν * (2 * Complex.sin ν / (ν + Complex.sin ν * Complex.cos ν)) := by ring

/-- Exact mode-by-mode agreement between the `\hat{τ} = 0` MCV homogeneous cooling mode and the
classical Carslaw--Jaeger Fourier solution mode `fourierSolMode` (`mcv-dual.tex`, line 1364). -/
theorem fourier_carslaw_jaeger_mode_eq {Bi : ℝ} (hBi : Bi ≠ 0) {ν : ℂ} (hν : ν ≠ 0)
    (hf : fourierTranscendental Bi ν = 0) (hden : ν + Complex.sin ν * Complex.cos ν ≠ 0)
    (t x : ℝ) :
    (initialCoeff 0 Bi (star ν) homInitialTemp homInitialFlux • rightEigenfn Bi ν x).1 *
        Complex.exp (eigenvalueOfRoot Bi ν * t) =
      fourierSolMode ν t x := by
  obtain ⟨hcos, hsin, htan_eq⟩ := (fourierTranscendental_eq_zero_iff hBi hν).mp hf
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi
  have htan : Complex.tan ν ≠ 0 := by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
  have hc := (initialCoeff_hom_fourier_limit hBi hν hf hden).2
  have hμ := (fourierEigenvalue_eq_eigenvalueOfRoot hBi hν hf).symm
  rw [Prod.smul_fst, smul_eq_mul, rightEigenfn_fst, hc, hμ, fourierEigenvalue_apply,
    fourierSolMode_apply]
  have hνtan : ν * (Complex.tan ν / (Bi : ℂ)) = 1 :=
    calc ν * (Complex.tan ν / (Bi : ℂ))
        = ((Bi : ℂ) / Complex.tan ν) * (Complex.tan ν / (Bi : ℂ)) := by rw [htan_eq]
      _ = 1 := by field_simp
  calc ν * fourierModeCoeffHom ν * (Complex.tan ν / (Bi : ℂ) * Complex.cos (ν * x)) *
        Complex.exp (-ν ^ 2 * t)
      = (ν * (Complex.tan ν / (Bi : ℂ))) *
          (fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.cos (ν * x)) := by ring
    _ = fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.cos (ν * x) := by
        rw [hνtan, one_mul]

/-- Every Fourier mode `fourierSolMode ν` with `fourierTranscendental Bi ν = 0` satisfies the
parabolic heat equation `∂_t ϑ = ∂_{xx} ϑ`, adiabatic left boundary condition `∂_x ϑ(t, 0) = 0`,
and convective Robin right boundary condition `-∂_x ϑ(t, 1) = Bi ϑ(t, 1)`. -/
theorem fourierSolMode_solves_heat_eq {Bi : ℝ} {ν : ℂ} (hf : fourierTranscendental Bi ν = 0)
    (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fourierSolMode ν s x) (-ν ^ 2 * fourierSolMode ν t x) t ∧
    HasDerivAt (fun y : ℝ ↦ fourierSolMode ν t y)
      (-ν * fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.sin (ν * x)) x ∧
    deriv (fun s : ℝ ↦ fourierSolMode ν s x) t =
      deriv (deriv (fun y : ℝ ↦ fourierSolMode ν t y)) x ∧
    deriv (fun y : ℝ ↦ fourierSolMode ν t y) 0 = 0 ∧
    -deriv (fun y : ℝ ↦ fourierSolMode ν t y) 1 = (Bi : ℂ) * fourierSolMode ν t 1 := by
  have hd_t : HasDerivAt (fun s : ℝ ↦ fourierSolMode ν s x) (-ν ^ 2 * fourierSolMode ν t x) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-ν ^ 2 * s))
        (Complex.exp (-ν ^ 2 * t) * (-ν ^ 2)) t :=
      (((hasDerivAt_id (t : ℂ)).const_mul (-ν ^ 2)).congr_deriv (mul_one _)).cexp.comp_ofReal
    exact ((hexp.const_mul (fourierModeCoeffHom ν)).mul_const (Complex.cos (ν * x))).congr_deriv
      (by rw [fourierSolMode_apply]; ring)
  have hd_x : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ fourierSolMode ν t z)
      (-ν * fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.sin (ν * y)) y := fun y ↦ by
    have hcos : HasDerivAt (fun z : ℝ ↦ Complex.cos (ν * z)) (-Complex.sin (ν * y) * ν) y :=
      (((hasDerivAt_id (y : ℂ)).const_mul ν).congr_deriv (mul_one _)).ccos.comp_ofReal
    exact ((hcos.const_mul (fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by rw [fourierSolMode_apply])).congr_deriv (by ring)
  have hd_xx : HasDerivAt (deriv (fun z : ℝ ↦ fourierSolMode ν t z))
      (-ν ^ 2 * fourierSolMode ν t x) x := by
    have hsin : HasDerivAt (fun y : ℝ ↦ Complex.sin (ν * y)) (Complex.cos (ν * x) * ν) x :=
      (((hasDerivAt_id (x : ℂ)).const_mul ν).congr_deriv (mul_one _)).csin.comp_ofReal
    exact (hsin.const_mul
      (-ν * fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (hd_x y).deriv)
      |>.congr_deriv (by rw [fourierSolMode_apply]; ring)
  refine ⟨hd_t, hd_x x, hd_t.deriv.trans hd_xx.deriv.symm, ?_, ?_⟩
  · rw [(hd_x 0).deriv]; simp
  · rw [(hd_x 1).deriv, fourierSolMode_apply]
    have hbc : ν * Complex.sin ν = (Bi : ℂ) * Complex.cos ν := by
      rw [fourierTranscendental_apply] at hf
      linear_combination -hf
    simp only [Complex.ofReal_one, mul_one]
    calc -(-ν * fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.sin ν)
        = (ν * Complex.sin ν) * (fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t)) := by ring
      _ = ((Bi : ℂ) * Complex.cos ν) *
            (fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t)) := by rw [hbc]
      _ = (Bi : ℂ) * (fourierModeCoeffHom ν * Complex.exp (-ν ^ 2 * t) * Complex.cos ν) := by ring

/-! ### Adiabatic boundary limit (`Bi = 0`), thermal wave speed, and arrival time -/

/-- In the adiabatic limit `Bi = 0`, the right and adjoint boundary conditions coincide
(`mcv-dual.tex`, line 1600). -/
theorem rightBC_zero_iff_adjointBC_zero (Ψ : ℝ → ℂ × ℂ) : RightBC 0 Ψ ↔ AdjointBC 0 Ψ := by
  simp [rightBC_iff, adjointBC_iff]

/-- Dimensionless dispersion-free thermal wave speed `\hat{v} = 1 / \sqrt{\hat{τ}}`
(`mcv-dual.tex`, line 1257). -/
@[nolint defsWithUnderscore]
noncomputable def mcvWaveSpeed (τHat : ℝ) : ℝ :=
  1 / Real.sqrt τHat

theorem mcvWaveSpeed_def : mcvWaveSpeed = fun τHat : ℝ ↦ 1 / Real.sqrt τHat := by
  rfl

@[simp]
theorem mcvWaveSpeed_apply (τHat : ℝ) : mcvWaveSpeed τHat = 1 / Real.sqrt τHat := by
  rfl

/-- Dimensionless dispersion-free wave arrival time `\hat{t}_{\mathrm{arr}} = \sqrt{\hat{τ}}`
(`mcv-dual.tex`, line 1257). -/
@[nolint defsWithUnderscore]
noncomputable def mcvArrivalTime (τHat : ℝ) : ℝ :=
  Real.sqrt τHat

theorem mcvArrivalTime_def : mcvArrivalTime = Real.sqrt := by
  rfl

@[simp]
theorem mcvArrivalTime_apply (τHat : ℝ) : mcvArrivalTime τHat = Real.sqrt τHat := by
  rfl

/-- Product identity `mcvWaveSpeed τHat * mcvArrivalTime τHat = 1` across the unit-length slab
`\hat{x} ∈ [0, 1]` for `\hat{τ} > 0` (`mcv-dual.tex`, line 1257). -/
theorem mcvWaveSpeed_mul_arrivalTime {τHat : ℝ} (hτ : 0 < τHat) :
    mcvWaveSpeed τHat * mcvArrivalTime τHat = 1 := by
  rw [mcvWaveSpeed_apply, mcvArrivalTime_apply, one_div_mul_cancel (Real.sqrt_pos.mpr hτ).ne']

/-! ### Real-valued projections and joint non-vacuity benchmark realizations -/

/-- Real-part projection of any complex solution to `SolvesDimensionlessMCV` yields a real
solution `SolvesDimensionlessMCV (𝕜 := ℝ)`. -/
theorem solvesDimensionlessMCV_re {τHat Bi : ℝ} {ϑ₀ χ₀ : ℝ → ℂ} {ϑ χ : ℝ → ℝ → ℂ}
    (h : SolvesDimensionlessMCV τHat Bi ϑ₀ χ₀ ϑ χ) :
    SolvesDimensionlessMCV τHat Bi (fun x ↦ (ϑ₀ x).re) (fun x ↦ (χ₀ x).re)
      (fun t x ↦ (ϑ t x).re) (fun t x ↦ (χ t x).re) := by
  rw [solvesDimensionlessMCV_iff] at h ⊢
  rcases h with ⟨hpde, hbc, hic⟩
  refine ⟨fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hpde t ht x hx with ⟨d1, d2, d3, d4, e1, e2⟩
    have hut := uniqueDiffOn_Ici 0 t ht
    have hux := uniqueDiffOn_Icc zero_lt_one x hx
    have hd1 : HasDerivWithinAt (fun s ↦ (ϑ s x).re)
        (derivWithin (fun s ↦ ϑ s x) (Ici 0) t).re (Ici 0) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t d1.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun s ↦ (χ s x).re)
        (derivWithin (fun s ↦ χ s x) (Ici 0) t).re (Ici 0) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t d2.hasDerivWithinAt
    have hd3 : HasDerivWithinAt (fun y ↦ (ϑ t y).re)
        (derivWithin (fun y ↦ ϑ t y) (Icc 0 1) x).re (Icc 0 1) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x d3.hasDerivWithinAt
    have hd4 : HasDerivWithinAt (fun y ↦ (χ t y).re)
        (derivWithin (fun y ↦ χ t y) (Icc 0 1) x).re (Icc 0 1) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x d4.hasDerivWithinAt
    refine ⟨hd1.differentiableWithinAt, hd2.differentiableWithinAt, hd3.differentiableWithinAt,
      hd4.differentiableWithinAt, ?_, ?_⟩
    · rw [hd1.derivWithin hut, hd4.derivWithin hux]
      simpa using congrArg Complex.re e1
    · rw [hd2.derivWithin hut, hd3.derivWithin hux, RCLike.ofReal_real_eq_id, id_eq]
      have he2 := congrArg Complex.re e2
      rw [RCLike.ofReal_eq_complex_ofReal] at he2
      simpa using he2
  · rcases hbc t ht with ⟨b1, b2⟩
    refine ⟨by simp [b1], ?_⟩
    have hb2 := congrArg Complex.re b2
    rw [RCLike.ofReal_eq_complex_ofReal] at hb2
    simpa [RCLike.ofReal_real_eq_id] using hb2
  · rcases hic x hx with ⟨i1, i2⟩
    exact ⟨by simp [i1], by simp [i2]⟩

/-- A real root `ν : ℝ` paired with a real amplitude `c₀ : ℝ` yields a strictly real-valued
`singleModeField` (`\mathrm{Im} = 0`). -/
theorem singleModeField_real_im_eq_zero (Bi ν c₀ t x : ℝ) :
    (singleModeField Bi (ν : ℂ) (c₀ : ℂ) t x).1.im = 0 ∧
      (singleModeField Bi (ν : ℂ) (c₀ : ℂ) t x).2.im = 0 := by
  have h1 : (singleModeField Bi (ν : ℂ) (c₀ : ℂ) t x).1 =
      (((c₀ * Real.exp (-(Bi * ν / Real.tan ν) * t) *
        (Real.tan ν / Bi * Real.cos (ν * x)) : ℝ)) : ℂ) := by
    simp only [singleModeField_fst, modeTimeCoeff_apply, eigenvalueOfRoot_apply, rightEigenfn_fst]
    have harg : -(Bi : ℂ) * (ν : ℂ) / Complex.tan (ν : ℂ) * (t : ℂ) =
        ((-(Bi * ν / Real.tan ν) * t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tan]; push_cast; ring
    have hnx : (ν : ℂ) * (x : ℂ) = ((ν * x : ℝ) : ℂ) := by norm_cast
    rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_tan, hnx, ← Complex.ofReal_cos]
    norm_cast
  have h2 : (singleModeField Bi (ν : ℂ) (c₀ : ℂ) t x).2 =
      (((c₀ * Real.exp (-(Bi * ν / Real.tan ν) * t) * Real.sin (ν * x) : ℝ)) : ℂ) := by
    simp only [singleModeField_snd, modeTimeCoeff_apply, eigenvalueOfRoot_apply, rightEigenfn_snd]
    have harg : -(Bi : ℂ) * (ν : ℂ) / Complex.tan (ν : ℂ) * (t : ℂ) =
        ((-(Bi * ν / Real.tan ν) * t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tan]; push_cast; ring
    have hnx : (ν : ℂ) * (x : ℂ) = ((ν * x : ℝ) : ℂ) := by norm_cast
    rw [harg, ← Complex.ofReal_exp, hnx, ← Complex.ofReal_sin]
    norm_cast
  rw [h1, h2]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

private theorem sin_sub_mul_cos_pos {ω : ℝ} (hω0 : 0 < ω) (hωpi : ω < Real.pi / 2) :
    0 < Real.sin ω - ω * Real.cos ω := by
  let f : ℝ → ℝ := fun y ↦ Real.sin y - y * Real.cos y
  have hf_cont : ContinuousOn f (Icc 0 (Real.pi / 2)) :=
    (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
  have hf_mono : StrictMonoOn f (Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hf_cont fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hd : HasDerivAt f (y * Real.sin y) y :=
      ((Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))).congr_deriv
        (by simp)
    rw [hd.deriv]
    exact mul_pos hy.1 (Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos]))
  have h0 : f 0 = 0 := by simp [f]
  rw [← h0]
  exact hf_mono ⟨le_rfl, (half_pos Real.pi_pos).le⟩ ⟨hω0.le, hωpi.le⟩ hω0

private theorem benchmark_table1_real_root :
    ∃ ν₀ : ℝ, ν₀ ∈ Ioo 0 (Real.pi / 4) ∧
      InRootHalfPlane (ν₀ : ℂ) ∧
      transcendentalEq 1 (1 / 5) (ν₀ : ℂ) = 0 ∧
      leftNormDenom 1 (1 / 5) (star (ν₀ : ℂ)) ≠ 0 ∧
      (eigenvalueOfRoot (1 / 5) (ν₀ : ℂ)).re < 0 ∧
      (eigenvalueOfRoot (1 / 5) (ν₀ : ℂ)).im = 0 ∧
      IsRightEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (ν₀ : ℂ))
        (rightEigenfn (1 / 5) (ν₀ : ℂ)) ∧
      IsAdjointEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (star (ν₀ : ℂ)))
        (leftEigenfn 1 (1 / 5) (star (ν₀ : ℂ))) ∧
      mcvInner 1 (leftEigenfn 1 (1 / 5) (star (ν₀ : ℂ))) (rightEigenfn (1 / 5) (ν₀ : ℂ)) = 1 ∧
      SolvesDimensionlessMCV 1 (1 / 5)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (ν₀ : ℂ) x).1)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (ν₀ : ℂ) x).2)
        (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).1)
        (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).2) ∧
      SolvesDimensionalMCV 1 1 1 1 (1 / 5) 1 0
        (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).1.re)
        (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).2.re)
        (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).1.re)
        (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).2.re) := by
  have heps : epsParam 1 (1 / 5) = 12 / 13 := by rw [epsParam_apply]; norm_num
  have hf0 : realRootFn (1 / 5) (12 / 13) 0 < 0 := by
    rw [realRootFn_zero]; norm_num
  have hfpi : 0 < realRootFn (1 / 5) (12 / 13) (Real.pi / 2) := by
    rw [realRootFn_apply, Real.cos_pi_div_two, mul_zero, sub_zero,
      Real.sinc_of_ne_zero (half_pos Real.pi_pos).ne', Real.sin_pi_div_two]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : 1 / 5 * (1 + 12 / 13) * (1 / (Real.pi / 2)) < 1 := by
      rw [show (1 / 5 : ℝ) * (1 + 12 / 13) * (1 / (Real.pi / 2)) = 10 / (13 * Real.pi) by ring]
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  obtain ⟨ω₀, hω₀_mem, hω₀_root⟩ := exists_realRoot_of_sign_change (1 / 5) (12 / 13)
    (half_pos Real.pi_pos) (mul_neg_of_neg_of_pos hf0 hfpi)
  let ν₀ : ℝ := ω₀ / 2
  have hν₀_mem : ν₀ ∈ Ioo 0 (Real.pi / 4) :=
    ⟨half_pos hω₀_mem.1, by dsimp [ν₀]; linarith [hω₀_mem.2]⟩
  have hν₀_hp : InRootHalfPlane (ν₀ : ℂ) := by
    rw [inRootHalfPlane_iff]; left; simp [hν₀_mem.1]
  have hω_eq : (2 : ℂ) * (ν₀ : ℂ) = (ω₀ : ℂ) := by dsimp [ν₀]; push_cast; ring
  have htr : transcendentalEq 1 (1 / 5) (ν₀ : ℂ) = 0 := by
    rw [← omegaTranscendental_two_mul_eq_zero_iff zero_le_one hν₀_hp.ne_zero, hω_eq,
      heps, omegaTranscendental_ofReal _ _ hω₀_mem.1.ne', hω₀_root, Complex.ofReal_zero]
  have hd_real : 0 < deriv (realRootFn (1 / 5) (12 / 13)) ω₀ := by
    rw [deriv_realRootFn_of_ne_zero _ _ hω₀_mem.1.ne']
    have hsin : 0 < Real.sin ω₀ :=
      Real.sin_pos_of_pos_of_lt_pi hω₀_mem.1 (by linarith [hω₀_mem.2, Real.pi_pos])
    have hnum : 0 < Real.sin ω₀ - ω₀ * Real.cos ω₀ := sin_sub_mul_cos_pos hω₀_mem.1 hω₀_mem.2
    have h1 : 0 < (12 / 13 : ℝ) * Real.sin ω₀ := by positivity
    have h2 : 0 < (1 / 5 : ℝ) * (1 + 12 / 13) * ((Real.sin ω₀ - ω₀ * Real.cos ω₀) / ω₀ ^ 2) :=
      mul_pos (by positivity) (div_pos hnum (sq_pos_of_pos hω₀_mem.1))
    rw [show (12 / 13 : ℝ) * Real.sin ω₀ -
        (1 / 5 : ℝ) * (1 + 12 / 13) * ((ω₀ * Real.cos ω₀ - Real.sin ω₀) / ω₀ ^ 2) =
        (12 / 13 : ℝ) * Real.sin ω₀ +
        (1 / 5 : ℝ) * (1 + 12 / 13) * ((Real.sin ω₀ - ω₀ * Real.cos ω₀) / ω₀ ^ 2) by ring]
    linarith
  have hd_cplx : deriv (omegaTranscendental (1 / 5) (epsParam 1 (1 / 5))) (2 * (ν₀ : ℂ)) ≠ 0 := by
    rw [hω_eq, heps, deriv_omegaTranscendental _ _ (Complex.ofReal_ne_zero.mpr hω₀_mem.1.ne')]
    have hd_eq : (12 / 13 : ℝ) * Complex.sin (ω₀ : ℂ) -
        ((1 / 5 : ℝ) : ℂ) * (1 + (12 / 13 : ℝ)) *
          (((ω₀ : ℂ) * Complex.cos (ω₀ : ℂ) - Complex.sin (ω₀ : ℂ)) / (ω₀ : ℂ) ^ 2) =
        ((deriv (realRootFn (1 / 5) (12 / 13)) ω₀ : ℝ) : ℂ) := by
      rw [deriv_realRootFn_of_ne_zero _ _ hω₀_mem.1.ne']
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
      push_cast; ring
    rw [hd_eq, Complex.ofReal_ne_zero]
    exact hd_real.ne'
  have hden : leftNormDenom 1 (1 / 5) (star (ν₀ : ℂ)) ≠ 0 :=
    (leftNormDenom_star_ne_zero_iff zero_lt_one (by norm_num) hν₀_hp.ne_zero htr).mpr hd_cplx
  have hR := isRightEigenpair_rightEigenfn zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    hν₀_hp.ne_zero htr
  have htr_star : transcendentalEq 1 (1 / 5) (star (ν₀ : ℂ)) = 0 := by
    rw [transcendentalEq_star, htr, star_zero]
  have hA := isAdjointEigenpair_leftEigenfn zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    (star_ne_zero.mpr hν₀_hp.ne_zero) htr_star hden
  have hsol_c := singleModeField_solvesDimensionlessMCV zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    hν₀_hp.ne_zero htr 1
  have hsol_r := solvesDimensionlessMCV_re hsol_c
  have hdim_iff := (solvesDimensionalMCV_iff_dimensionless (ρ := 1) (c := 1) (τ := 1) (lam := 1)
    (α := 1 / 5) (X := 1) (T_inf := 0) (Θ_u := 1) zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one one_ne_zero
    (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).1.re)
    (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).2.re)
    (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).1.re)
    (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).2.re)).mpr
  have hdim : SolvesDimensionalMCV 1 1 1 1 (1 / 5) 1 0
      (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).1.re)
      (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).2.re)
      (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).1.re)
      (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).2.re) := by
    apply hdim_iff
    have htau1 : dimlessTau 1 1 1 1 1 = 1 := by
      simp [dimlessTau_apply, diffusiveTimeScale_apply, thermalDiffusivity_apply]
    have hbi1 : biotNumber 1 (1 / 5) 1 = 1 / 5 := by simp [biotNumber_apply]
    have htd1 : diffusiveTimeScale 1 1 1 1 = 1 := by
      simp [diffusiveTimeScale_apply, thermalDiffusivity_apply]
    simpa [htau1, hbi1, htd1, dimlessTemp_apply, dimlessFlux_apply] using hsol_r
  exact ⟨ν₀, hν₀_mem, hν₀_hp, htr, hden,
    rightEigenpair_re_lt_zero zero_lt_one (by norm_num) hR,
    eigenvalueOfRoot_im_eq_zero_of_im_eq_zero (Complex.ofReal_im ν₀),
    hR, hA,
    mcvInner_leftEigenfn_rightEigenfn_eq_one (by norm_num) hν₀_hp.ne_zero hden,
    hsol_c, hdim⟩

private theorem benchmark_table1_complex_roots :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ ν_pos ν_neg : ℕ → ℂ, ∀ k ≥ k₀,
      InRootHalfPlane (ν_pos k) ∧ InRootHalfPlane (ν_neg k) ∧
      transcendentalEq 1 (1 / 5) (ν_pos k) = 0 ∧
      transcendentalEq 1 (1 / 5) (ν_neg k) = 0 ∧
      ν_neg k = star (ν_pos k) ∧ ν_pos k ≠ ν_neg k ∧
      0 < (ν_pos k).im ∧ (ν_neg k).im < 0 ∧
      2 * (ν_pos k) ∈ ball (asymptoticRoot (epsParam 1 (1 / 5)) (k : ℤ) 1)
        (asymptoticRadius (epsParam 1 (1 / 5))) ∧
      leftNormDenom 1 (1 / 5) (star (ν_pos k)) ≠ 0 ∧
      leftNormDenom 1 (1 / 5) (star (ν_neg k)) ≠ 0 ∧
      IsRightEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (ν_pos k))
        (rightEigenfn (1 / 5) (ν_pos k)) ∧
      IsRightEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (ν_neg k))
        (rightEigenfn (1 / 5) (ν_neg k)) ∧
      IsAdjointEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (star (ν_pos k)))
        (leftEigenfn 1 (1 / 5) (star (ν_pos k))) ∧
      IsAdjointEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (star (ν_neg k)))
        (leftEigenfn 1 (1 / 5) (star (ν_neg k))) ∧
      (eigenvalueOfRoot (1 / 5) (ν_pos k)).re < 0 ∧
      (eigenvalueOfRoot (1 / 5) (ν_neg k)).re < 0 ∧
      SolvesDimensionlessMCV 1 (1 / 5)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (ν_pos k) x).1)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (ν_pos k) x).2)
        (fun t x ↦ (singleModeField (1 / 5) (ν_pos k) 1 t x).1)
        (fun t x ↦ (singleModeField (1 / 5) (ν_pos k) 1 t x).2) ∧
      SolvesDimensionlessMCV 1 (1 / 5)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (ν_neg k) x).1)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (ν_neg k) x).2)
        (fun t x ↦ (singleModeField (1 / 5) (ν_neg k) 1 t x).1)
        (fun t x ↦ (singleModeField (1 / 5) (ν_neg k) 1 t x).2) := by
  classical
  have hne : (1 : ℝ) * (1 / 5 : ℝ) ^ 2 ≠ 1 := by norm_num
  have hε0 : epsParam 1 (1 / 5) ≠ 0 := by rw [epsParam_apply]; norm_num
  have hε1 : |epsParam 1 (1 / 5)| < 1 := abs_lt.mpr (epsParam_bounds zero_lt_one (by norm_num))
  obtain ⟨k₀, hk₀_pos, _, _, hrouche⟩ :=
    asymptotic_spectrum_rouche (τHat := 1) (Bi := 1 / 5) zero_lt_one (by norm_num) hne
  let ω_pos : ℕ → ℂ := fun k ↦
    if hk : k₀ ≤ k then ((hrouche k hk 1 (by simp)).1.exists).choose else 1
  let ω_neg : ℕ → ℂ := fun k ↦
    if hk : k₀ ≤ k then ((hrouche k hk (-1) (by simp)).1.exists).choose else 1
  refine ⟨k₀, hk₀_pos, fun k ↦ ω_pos k / 2, fun k ↦ ω_neg k / 2, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀_pos.trans_le hk
  have hp_spec := ((hrouche k hk 1 (by simp)).1.exists).choose_spec
  have hn_spec := ((hrouche k hk (-1) (by simp)).1.exists).choose_spec
  have hωp_eq : ω_pos k = ((hrouche k hk 1 (by simp)).1.exists).choose := dite_eq_left hk
  have hωn_eq : ω_neg k = ((hrouche k hk (-1) (by simp)).1.exists).choose := dite_eq_left hk
  rw [← hωp_eq] at hp_spec
  rw [← hωn_eq] at hn_spec
  have hp_all := (hrouche k hk 1 (by simp)).2 (ω_pos k) hp_spec.1 hp_spec.2
  have hn_all := (hrouche k hk (-1) (by simp)).2 (ω_neg k) hn_spec.1 hn_spec.2
  rcases hp_all with ⟨_, hp_im, hp_hp, _, _, hp_den, _⟩
  rcases hn_all with ⟨_, hn_im, hn_hp, _, _, hn_den, _⟩
  obtain ⟨hω_conj, hω_ne⟩ := asymptoticRoot_conj_pair hε0 hε1 hk1 hp_spec.1 hp_spec.2
    (hrouche k hk (-1) (by simp)).1 hn_spec.1 hn_spec.2
  have htr_p : transcendentalEq 1 (1 / 5) (ω_pos k / 2) = 0 := by
    rw [← omegaTranscendental_two_mul_eq_zero_iff zero_le_one hp_hp.ne_zero,
      show 2 * (ω_pos k / 2) = ω_pos k by ring]
    exact hp_spec.2
  have htr_n : transcendentalEq 1 (1 / 5) (ω_neg k / 2) = 0 := by
    rw [← omegaTranscendental_two_mul_eq_zero_iff zero_le_one hn_hp.ne_zero,
      show 2 * (ω_neg k / 2) = ω_neg k by ring]
    exact hn_spec.2
  have hν_conj : ω_neg k / 2 = star (ω_pos k / 2) := by
    rw [hω_conj, RCLike.star_def, map_div₀, map_ofNat]
  have hν_ne : ω_pos k / 2 ≠ ω_neg k / 2 := fun heq ↦ hω_ne (by linear_combination 2 * heq)
  have hp_tr_star : transcendentalEq 1 (1 / 5) (star (ω_pos k / 2)) = 0 := by
    rw [transcendentalEq_star, htr_p, star_zero]
  have hn_tr_star : transcendentalEq 1 (1 / 5) (star (ω_neg k / 2)) = 0 := by
    rw [transcendentalEq_star, htr_n, star_zero]
  have hRp := isRightEigenpair_rightEigenfn zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    hp_hp.ne_zero htr_p
  have hRn := isRightEigenpair_rightEigenfn zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    hn_hp.ne_zero htr_n
  have hAp := isAdjointEigenpair_leftEigenfn zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    (star_ne_zero.mpr hp_hp.ne_zero) hp_tr_star hp_den
  have hAn := isAdjointEigenpair_leftEigenfn zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    (star_ne_zero.mpr hn_hp.ne_zero) hn_tr_star hn_den
  refine ⟨hp_hp, hn_hp, htr_p, htr_n, hν_conj, hν_ne,
    by simpa using half_pos (by linarith : 0 < (ω_pos k).im),
    by simpa using div_neg_of_neg_of_pos (by linarith : (ω_neg k).im < 0) two_pos,
    by simpa [show 2 * (ω_pos k / 2) = ω_pos k by ring] using hp_spec.1,
    hp_den, hn_den, hRp, hRn, hAp, hAn,
    rightEigenpair_re_lt_zero zero_lt_one (by norm_num) hRp,
    rightEigenpair_re_lt_zero zero_lt_one (by norm_num) hRn,
    singleModeField_solvesDimensionlessMCV zero_lt_one (by norm_num) hp_hp.ne_zero htr_p 1,
    singleModeField_solvesDimensionlessMCV zero_lt_one (by norm_num) hn_hp.ne_zero htr_n 1⟩

private theorem benchmark_table1_fd_step :
    2 * 100 - 1 ≠ 2 * 100 ∧
      IsUnit (1 - (1 : ℝ) • fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5)) ∧
      ∃ YPrev YNext : Fin (2 * 100 - 1) → ℝ,
        YNext ≠ YPrev ∧
        YNext = ((1 - (1 : ℝ) • fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5))⁻¹) *ᵥ YPrev ∧
        YNext = YPrev + fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5) *ᵥ
          ((1 - (1 : ℝ)) • YPrev + (1 : ℝ) • YNext) ∧
        fdWeightedEnergy 100 1 YNext < fdWeightedEnergy 100 1 YPrev := by
  have hN : 1 ≤ (100 : ℕ) := by decide
  have hunit := isUnit_one_sub_smul_fdMatrix hN (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (0 : ℝ) ≤ 1)
  let A := fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5)
  let YPrev : Fin (2 * 100 - 1) → ℝ := fun _ ↦ 1
  let YNext : Fin (2 * 100 - 1) → ℝ := (1 - (1 : ℝ) • A)⁻¹ *ᵥ YPrev
  have hexpl : YNext = ((1 - (1 : ℝ) • A)⁻¹ * (1 + (1 - (1 : ℝ)) • A)) *ᵥ YPrev := by
    simp [YNext]
  have hstep : YNext = YPrev + A *ᵥ ((1 - (1 : ℝ)) • YPrev + (1 : ℝ) • YNext) :=
    (matrixStep_iff_explicit_update hN (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by norm_num : (0 : ℝ) ≤ 1) YPrev YNext).mpr hexpl
  have hne : YNext ≠ YPrev := by
    intro heq
    have hstep0 := hstep
    rw [heq, show (1 - (1 : ℝ)) • YPrev + (1 : ℝ) • YPrev = YPrev by simp] at hstep0
    have hA0 : A *ᵥ YPrev = 0 := by
      have hsub := congrArg (· - YPrev) hstep0
      simpa using hsub.symm
    have hinner := fdWeightedInner_fdMatrix_mulVec hN (Δt := 1 / 1000) (Δx := 1 / 100)
      (τHat := 1) (Bi := 1 / 5) (by norm_num) one_ne_zero YPrev
    rw [show fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5) = A from rfl, hA0] at hinner
    have hzero : fdWeightedInner 100 1 YPrev (0 : Fin (2 * 100 - 1) → ℝ) = 0 := by simp
    rw [hzero] at hinner
    simp only [YPrev, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hinner
    norm_num at hinner
  have hdecay := (fdWeightedEnergy_implicitEuler_sub hN (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5) hstep).2 hne
  exact ⟨fdSystemDim_ne_two_mul 100 hN, hunit, YPrev, YNext, hne, rfl, hstep, hdecay⟩

/-- Joint non-vacuity realization for the benchmark configuration (`ρ = 1, c = 1, λ = 1, X = 1,
τ = 1, α = 1 / 5, T_∞ = 0, Θ_u = 1`, yielding `\hat{τ} = 1, Bi = 1 / 5`, Table I and
`N = 100` implicit Euler scheme in Subsection III.A.1, lines 1143–1168): simultaneously exhibits
the unique real mode `ν₀ ∈ (0, π / 4)`, empty purely imaginary spectrum, the infinite Rouché
conjugate-pair spectral family with complete Kronecker-delta biorthonormality, dimensional and
dimensionless PDE solutions, and a strict energy-decaying implicit Euler matrix step. -/
theorem benchmark_table1_joint_nonvacuity :
    dimlessTau 1 1 1 1 1 = 1 ∧
    biotNumber 1 (1 / 5) 1 = 1 / 5 ∧
    dimlessTau 1 1 1 1 1 * biotNumber 1 (1 / 5) 1 ^ 2 ≠ 1 ∧
    {β : ℝ | 0 < β ∧ imagRootFn (1 / 5) (epsParam 1 (1 / 5)) β = 0} = ∅ ∧
    (∃ ν₀ : ℝ, ν₀ ∈ Ioo 0 (Real.pi / 4) ∧
      ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ ν_pos ν_neg : ℕ → ℂ,
      let νAll : Option (ℕ × Bool) → ℂ := fun
        | none => (ν₀ : ℂ)
        | some (k, true) => ν_pos (k + k₀)
        | some (k, false) => ν_neg (k + k₀)
      Function.Injective νAll ∧
      (∀ i, InRootHalfPlane (νAll i) ∧ transcendentalEq 1 (1 / 5) (νAll i) = 0 ∧
        leftNormDenom 1 (1 / 5) (star (νAll i)) ≠ 0 ∧
        (eigenvalueOfRoot (1 / 5) (νAll i)).re < 0 ∧
        IsRightEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (νAll i))
          (rightEigenfn (1 / 5) (νAll i)) ∧
        IsAdjointEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (star (νAll i)))
          (leftEigenfn 1 (1 / 5) (star (νAll i))) ∧
        SolvesDimensionlessMCV 1 (1 / 5)
          (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (νAll i) x).1)
          (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (νAll i) x).2)
          (fun t x ↦ (singleModeField (1 / 5) (νAll i) 1 t x).1)
          (fun t x ↦ (singleModeField (1 / 5) (νAll i) 1 t x).2)) ∧
      (∀ m n, mcvInner 1 (leftEigenfn 1 (1 / 5) (star (νAll m)))
        (rightEigenfn (1 / 5) (νAll n)) = if m = n then 1 else 0) ∧
      (∀ k ≥ k₀, ν_neg k = star (ν_pos k) ∧ ν_pos k ≠ ν_neg k ∧
        0 < (ν_pos k).im ∧ (ν_neg k).im < 0) ∧
      SolvesDimensionalMCV 1 1 1 1 (1 / 5) 1 0
        (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).1.re)
        (fun x ↦ (rightEigenfn (1 / 5) (ν₀ : ℂ) x).2.re)
        (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).1.re)
        (fun t x ↦ (singleModeField (1 / 5) (ν₀ : ℂ) 1 t x).2.re)) ∧
    2 * 100 - 1 ≠ 2 * 100 ∧
    IsUnit (1 - (1 : ℝ) • fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5)) ∧
    (∃ YPrev YNext : Fin (2 * 100 - 1) → ℝ,
      YNext ≠ YPrev ∧
      YNext = ((1 - (1 : ℝ) • fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5))⁻¹) *ᵥ YPrev ∧
      YNext = YPrev + fdMatrix 100 (1 / 1000) (1 / 100) 1 (1 / 5) *ᵥ
        ((1 - (1 : ℝ)) • YPrev + (1 : ℝ) • YNext) ∧
      fdWeightedEnergy 100 1 YNext < fdWeightedEnergy 100 1 YPrev) := by
  have htau : dimlessTau 1 1 1 1 1 = 1 := by
    simp [dimlessTau_apply, diffusiveTimeScale_apply, thermalDiffusivity_apply]
  have hbi : biotNumber 1 (1 / 5) 1 = 1 / 5 := by simp [biotNumber_apply]
  have hnoimag : {β : ℝ | 0 < β ∧ imagRootFn (1 / 5) (epsParam 1 (1 / 5)) β = 0} = ∅ := by
    obtain ⟨_, ⟨_, _, _, _, _, _, hreg⟩, -⟩ :=
      imagRoot_regime1 (Bi := 1 / 5) (by norm_num) (by norm_num)
    have heps : epsParam 1 (1 / 5) = 12 / 13 := by rw [epsParam_apply]; norm_num
    have hsep3 : sepEps3 (1 / 5) ≤ 12 / 13 := by rw [sepEps3_apply]; norm_num
    exact (hreg (epsParam 1 (1 / 5)) (heps ▸ hsep3) (heps ▸ by norm_num)).2
  obtain ⟨ν₀, hν₀_mem, hν₀_hp, hν₀_tr, hν₀_den, hν₀_re, _, hν₀_R, hν₀_A, _, hν₀_sol, hν₀_dim⟩ :=
    benchmark_table1_real_root
  obtain ⟨k₀, hk₀_pos, ν_pos, ν_neg, hcplx⟩ := benchmark_table1_complex_roots
  obtain ⟨hdim_ne, hunit, hfd_ex⟩ := benchmark_table1_fd_step
  refine ⟨htau, hbi, by rw [htau, hbi]; norm_num, hnoimag, ?_, hdim_ne, hunit, hfd_ex⟩
  refine ⟨ν₀, hν₀_mem, k₀, hk₀_pos, ν_pos, ν_neg, ?_⟩
  intro νAll
  have hprop : ∀ i, InRootHalfPlane (νAll i) ∧ transcendentalEq 1 (1 / 5) (νAll i) = 0 ∧
      leftNormDenom 1 (1 / 5) (star (νAll i)) ≠ 0 ∧
      (eigenvalueOfRoot (1 / 5) (νAll i)).re < 0 ∧
      IsRightEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (νAll i))
        (rightEigenfn (1 / 5) (νAll i)) ∧
      IsAdjointEigenpair 1 (1 / 5) (eigenvalueOfRoot (1 / 5) (star (νAll i)))
        (leftEigenfn 1 (1 / 5) (star (νAll i))) ∧
      SolvesDimensionlessMCV 1 (1 / 5)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (νAll i) x).1)
        (fun x ↦ ((1 : ℂ) • rightEigenfn (1 / 5) (νAll i) x).2)
        (fun t x ↦ (singleModeField (1 / 5) (νAll i) 1 t x).1)
        (fun t x ↦ (singleModeField (1 / 5) (νAll i) 1 t x).2) := by
    rintro (none | ⟨k, b⟩)
    · exact ⟨hν₀_hp, hν₀_tr, hν₀_den, hν₀_re, hν₀_R, hν₀_A, hν₀_sol⟩
    · cases b
      · have h := hcplx (k + k₀) (Nat.le_add_left k₀ k)
        exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · have h := hcplx (k + k₀) (Nat.le_add_left k₀ k)
        exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hinj : Function.Injective νAll := by
    have hball_inj : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
        ν_pos (k₁ + k₀) ≠ ν_pos (k₂ + k₀) := by
      intro k₁ k₂ hne heq
      have h1 := (hcplx (k₁ + k₀) (Nat.le_add_left k₀ k₁)).2.2.2.2.2.2.2.2.1
      have h2 := (hcplx (k₂ + k₀) (Nat.le_add_left k₀ k₂)).2.2.2.2.2.2.2.2.1
      have hr : asymptoticRadius (epsParam 1 (1 / 5)) ≤ 1 / 2 := by
        rw [asymptoticRadius_apply]; exact min_le_left _ _
      have heps_pos : 0 < epsParam 1 (1 / 5) := by rw [epsParam_apply]; norm_num
      have hd1 : |((2 * ν_pos (k₁ + k₀)).re - 2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi)| < 1 / 2 := by
        have := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp h1)
        rw [Complex.sub_re, asymptoticRoot_re, ite_eq_left_iff.mpr fun h ↦ absurd heps_pos h]
          at this
        push_cast at this ⊢
        exact this.trans_le hr
      have hd2 : |((2 * ν_pos (k₂ + k₀)).re - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi)| < 1 / 2 := by
        have := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp h2)
        rw [Complex.sub_re, asymptoticRoot_re, ite_eq_left_iff.mpr fun h ↦ absurd heps_pos h]
          at this
        push_cast at this ⊢
        exact this.trans_le hr
      have hd_eq : (2 * ν_pos (k₁ + k₀)).re = (2 * ν_pos (k₂ + k₀)).re := by rw [heq]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hdiff : 2 * Real.pi ≤ |2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi -
          2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi| := by
        have hsub : 2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi =
            (((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hint : (1 : ℝ) ≤ |((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr (by omega))
          exact_mod_cast this
        calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
          _ ≤ |((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| * (2 * Real.pi) :=
              mul_le_mul_of_nonneg_right hint (by positivity)
      have htri : |2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi| ≤
          |(2 * ν_pos (k₁ + k₀)).re - 2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi| +
          |(2 * ν_pos (k₂ + k₀)).re - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi| := by
        calc |2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi|
            = |(2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi - (2 * ν_pos (k₁ + k₀)).re) +
                ((2 * ν_pos (k₂ + k₀)).re - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi)| := by
                rw [hd_eq]; ring_nf
          _ ≤ |2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi - (2 * ν_pos (k₁ + k₀)).re| +
                |(2 * ν_pos (k₂ + k₀)).re - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi| := abs_add_le _ _
          _ = |(2 * ν_pos (k₁ + k₀)).re - 2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi| +
                |(2 * ν_pos (k₂ + k₀)).re - 2 * ((k₂ + k₀ : ℕ) : ℝ) * Real.pi| := by
                rw [abs_sub_comm (2 * ((k₁ + k₀ : ℕ) : ℝ) * Real.pi)]
      linarith [abs_lt.mp hd1, abs_lt.mp hd2]
    rintro (none | ⟨k₁, b₁⟩) (none | ⟨k₂, b₂⟩) heq
    · rfl
    · cases b₂
      · have h := (hcplx (k₂ + k₀) (Nat.le_add_left k₀ k₂)).2.2.2.2.2.2.2.1
        have him : (νAll none).im = (νAll (some (k₂, false))).im := congrArg Complex.im heq
        simp only [νAll, Complex.ofReal_im] at him
        linarith
      · have h := (hcplx (k₂ + k₀) (Nat.le_add_left k₀ k₂)).2.2.2.2.2.2.1
        have him : (νAll none).im = (νAll (some (k₂, true))).im := congrArg Complex.im heq
        simp only [νAll, Complex.ofReal_im] at him
        linarith
    · cases b₁
      · have h := (hcplx (k₁ + k₀) (Nat.le_add_left k₀ k₁)).2.2.2.2.2.2.2.1
        have him : (νAll (some (k₁, false))).im = (νAll none).im := congrArg Complex.im heq
        simp only [νAll, Complex.ofReal_im] at him
        linarith
      · have h := (hcplx (k₁ + k₀) (Nat.le_add_left k₀ k₁)).2.2.2.2.2.2.1
        have him : (νAll (some (k₁, true))).im = (νAll none).im := congrArg Complex.im heq
        simp only [νAll, Complex.ofReal_im] at him
        linarith
    · cases b₁ <;> cases b₂
      · by_cases hk : k₁ = k₂
        · subst hk; rfl
        · exfalso
          have hc1 := (hcplx (k₁ + k₀) (Nat.le_add_left k₀ k₁)).2.2.2.2.1
          have hc2 := (hcplx (k₂ + k₀) (Nat.le_add_left k₀ k₂)).2.2.2.2.1
          dsimp only [νAll] at heq
          rw [hc1, hc2] at heq
          exact hball_inj hk (star_injective heq)
      · have h1 := (hcplx (k₁ + k₀) (Nat.le_add_left k₀ k₁)).2.2.2.2.2.2.2.1
        have h2 := (hcplx (k₂ + k₀) (Nat.le_add_left k₀ k₂)).2.2.2.2.2.2.1
        have him := congrArg Complex.im heq
        dsimp only [νAll] at him
        linarith
      · have h1 := (hcplx (k₁ + k₀) (Nat.le_add_left k₀ k₁)).2.2.2.2.2.2.1
        have h2 := (hcplx (k₂ + k₀) (Nat.le_add_left k₀ k₂)).2.2.2.2.2.2.2.1
        have him := congrArg Complex.im heq
        dsimp only [νAll] at him
        linarith
      · by_cases hk : k₁ = k₂
        · subst hk; rfl
        · exact absurd heq (hball_inj hk)
  refine ⟨hinj, hprop, fun m n ↦ ?_, fun k hk ↦ ?_, hν₀_dim⟩
  · exact mcvInner_leftEigenfn_rightEigenfn_kronecker zero_lt_one (by norm_num) hinj
      (fun i ↦ (hprop i).1) (fun i ↦ (hprop i).2.1) (fun i ↦ (hprop i).2.2.1) m n
  · have h := hcplx k hk
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Critical parameter realization `\hat{τ} = 1, Bi = 1` (`\hat{τ} Bi = 1`): the special affine
mode `specialModeField 1 1` solves both `SolvesDimensionlessMCV 1 1` (complex and real) and
dimensional `SolvesDimensionalMCV 1 1 1 1 1 1 0`, with nonvanishing left-right scalar product
`-2 / 3`. -/
theorem benchmark_special_mode_nonempty :
    IsRightEigenpair 1 1 (-1 / (1 : ℂ)) (specialRightEigenfn 1) ∧
    mcvInner 1 (parityFlip (specialRightEigenfn 1)) (specialRightEigenfn 1) = -2 / 3 ∧
    SolvesDimensionlessMCV 1 1
      (fun x ↦ ((1 : ℂ) • specialRightEigenfn 1 x).1)
      (fun x ↦ ((1 : ℂ) • specialRightEigenfn 1 x).2)
      (fun t x ↦ (specialModeField 1 1 t x).1)
      (fun t x ↦ (specialModeField 1 1 t x).2) ∧
    SolvesDimensionalMCV 1 1 1 1 1 1 0
      (fun x ↦ (specialRightEigenfn 1 x).1.re)
      (fun x ↦ (specialRightEigenfn 1 x).2.re)
      (fun t x ↦ (specialModeField 1 1 t x).1.re)
      (fun t x ↦ (specialModeField 1 1 t x).2.re) := by
  have hpair : IsRightEigenpair 1 1 (-1 / (1 : ℂ)) (specialRightEigenfn 1) :=
    (isRightEigenpair_neg_inv_tauHat_iff zero_lt_one).mpr
      ⟨mul_one 1, 1, one_ne_zero, fun x _ ↦ by simp⟩
  have hinner : mcvInner 1 (parityFlip (specialRightEigenfn 1)) (specialRightEigenfn 1) =
      -2 / 3 := by
    rw [mcvInner_specialRightEigenfn one_ne_zero]; norm_num
  have hsol_c := specialModeField_solvesDimensionlessMCV zero_lt_one zero_lt_one (mul_one 1) 1
  have hsol_r := solvesDimensionlessMCV_re hsol_c
  have hdim_iff := (solvesDimensionalMCV_iff_dimensionless (ρ := 1) (c := 1) (τ := 1) (lam := 1)
    (α := 1) (X := 1) (T_inf := 0) (Θ_u := 1) zero_lt_one zero_lt_one zero_lt_one one_ne_zero
    zero_lt_one one_ne_zero
    (fun x ↦ (specialRightEigenfn 1 x).1.re)
    (fun x ↦ (specialRightEigenfn 1 x).2.re)
    (fun t x ↦ (specialModeField 1 1 t x).1.re)
    (fun t x ↦ (specialModeField 1 1 t x).2.re)).mpr
  have hdim : SolvesDimensionalMCV 1 1 1 1 1 1 0
      (fun x ↦ (specialRightEigenfn 1 x).1.re)
      (fun x ↦ (specialRightEigenfn 1 x).2.re)
      (fun t x ↦ (specialModeField 1 1 t x).1.re)
      (fun t x ↦ (specialModeField 1 1 t x).2.re) := by
    apply hdim_iff
    have htau1 : dimlessTau 1 1 1 1 1 = 1 := by
      simp [dimlessTau_apply, diffusiveTimeScale_apply, thermalDiffusivity_apply]
    have hbi1 : biotNumber 1 1 1 = 1 := by simp [biotNumber_apply]
    have htd1 : diffusiveTimeScale 1 1 1 1 = 1 := by
      simp [diffusiveTimeScale_apply, thermalDiffusivity_apply]
    simpa [htau1, hbi1, htd1, dimlessTemp_apply, dimlessFlux_apply] using hsol_r
  exact ⟨hpair, hinner, hsol_c, hdim⟩

private theorem abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have hsq : ‖Complex.sin z‖ ^ 2 = (Complex.sin z).re ^ 2 + (Complex.sin z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have hre : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [hsin, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
    rw [hsin, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hle : |Real.sinh z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, hsq, hre, him]
    have hc : (Real.cosh z.im) ^ 2 = (Real.sinh z.im) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq z.im]
    calc (Real.sinh z.im) ^ 2
        ≤ (Real.sin z.re) ^ 2 + (Real.sinh z.im) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = (Real.sin z.re) ^ 2 +
            ((Real.sin z.re) ^ 2 + (Real.cos z.re) ^ 2) * (Real.sinh z.im) ^ 2 := by
            rw [Real.sin_sq_add_cos_sq, one_mul]
      _ = (Real.sin z.re) ^ 2 * ((Real.sinh z.im) ^ 2 + 1) +
            (Real.cos z.re) ^ 2 * (Real.sinh z.im) ^ 2 := by ring
      _ = (Real.sin z.re * Real.cosh z.im) ^ 2 +
            (Real.cos z.re * Real.sinh z.im) ^ 2 := by
            rw [mul_pow, mul_pow, hc]
  exact le_of_sq_le_sq hle (norm_nonneg _)

private theorem abs_sinh_im_le_norm_cos (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.cos z‖ := by
  have hsq : ‖Complex.cos z‖ ^ 2 = (Complex.cos z).re ^ 2 + (Complex.cos z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcos : Complex.cos z =
      ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) -
        ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_eq]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have hre : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [hcos, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (Complex.cos z).im = -Real.sin z.re * Real.sinh z.im := by
    rw [hcos, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hle : |Real.sinh z.im| ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by
    rw [sq_abs, hsq, hre, him]
    have hc : (Real.cosh z.im) ^ 2 = (Real.sinh z.im) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq z.im]
    calc (Real.sinh z.im) ^ 2
        ≤ (Real.cos z.re) ^ 2 + (Real.sinh z.im) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = (Real.cos z.re) ^ 2 +
            ((Real.sin z.re) ^ 2 + (Real.cos z.re) ^ 2) * (Real.sinh z.im) ^ 2 := by
            rw [Real.sin_sq_add_cos_sq, one_mul]
      _ = (Real.cos z.re) ^ 2 * ((Real.sinh z.im) ^ 2 + 1) +
            (Real.sin z.re) ^ 2 * (Real.sinh z.im) ^ 2 := by ring
      _ = (Real.cos z.re * Real.cosh z.im) ^ 2 +
            (-Real.sin z.re * Real.sinh z.im) ^ 2 := by
            rw [mul_pow, mul_pow, neg_sq, hc]
  exact le_of_sq_le_sq hle (norm_nonneg _)

/-- Non-vacuity witness for `mcvModalSeries_solvesDimensionlessMCV` and
`mcvModalSeries_coeff_eq_initialCoeff` at the benchmark parameters `\hat{τ} = 1, Bi = 1 / 5`:
exhibits an injective infinite sequence of complex Rouché spectral roots `ν : ℕ → ℂ` and
strictly nonzero coefficients `c₀ : ℕ → ℂ` (`∀ n, c₀ n ≠ 0`) satisfying the Weierstrass M-test
summability hypothesis `hM`, so `mcvModalSeries (1 / 5) ν c₀` solves `SolvesDimensionlessMCV`
and every `c₀ m` matches `initialCoeff` of its `t = 0` trace. -/
theorem benchmark_mcvModalSeries_nonvacuity :
    ∃ ν c₀ : ℕ → ℂ,
      Function.Injective ν ∧
      (∀ n, InRootHalfPlane (ν n) ∧ transcendentalEq 1 (1 / 5) (ν n) = 0) ∧
      (∀ n, leftNormDenom 1 (1 / 5) (star (ν n)) ≠ 0) ∧
      (∀ n, c₀ n ≠ 0) ∧
      Summable (fun n : ℕ ↦ ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot (1 / 5) (ν n)).re) *
        (1 + ‖eigenvalueOfRoot (1 / 5) (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / (1 / 5)) *
        (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|)) ∧
      SolvesDimensionlessMCV 1 (1 / 5)
        (fun x ↦ ∑' n, (c₀ n • rightEigenfn (1 / 5) (ν n) x).1)
        (fun x ↦ ∑' n, (c₀ n • rightEigenfn (1 / 5) (ν n) x).2)
        (fun t x ↦ (mcvModalSeries (1 / 5) ν c₀ t x).1)
        (fun t x ↦ (mcvModalSeries (1 / 5) ν c₀ t x).2) ∧
      ∀ m, c₀ m = initialCoeff 1 (1 / 5) (star (ν m))
        (fun x ↦ (mcvModalSeries (1 / 5) ν c₀ 0 x).1)
        (fun x ↦ (mcvModalSeries (1 / 5) ν c₀ 0 x).2) := by
  obtain ⟨k₀, _, ν_pos, _, hcplx⟩ := benchmark_table1_complex_roots
  let ν : ℕ → ℂ := fun n ↦ ν_pos (n + k₀)
  let ε : ℝ := epsParam 1 (1 / 5)
  have hε_pos : 0 < ε := by dsimp [ε]; rw [epsParam_apply]; norm_num
  have hε_lt : ε < 1 := by dsimp [ε]; rw [epsParam_apply]; norm_num
  let β₀ : ℝ := Real.arcosh (1 / |ε|)
  have hβ₀_pos : 0 < β₀ := by
    dsimp [β₀]
    refine Real.arcosh_pos ?_
    rw [abs_of_pos hε_pos]
    exact (one_lt_div hε_pos).mpr hε_lt
  have hball : ∀ n : ℕ, 2 * ν n ∈ ball (asymptoticRoot ε ((n + k₀ : ℕ) : ℤ) 1)
      (asymptoticRadius ε) := fun n ↦
    (hcplx (n + k₀) (Nat.le_add_left k₀ n)).2.2.2.2.2.2.2.2.1
  have hrad_re : asymptoticRadius ε ≤ 1 / 2 := by
    rw [asymptoticRadius_apply]; exact min_le_left _ _
  have hrad_im : asymptoticRadius ε ≤ β₀ / 2 := by
    rw [asymptoticRadius_apply]; exact min_le_right _ _
  have hre_bd : ∀ n : ℕ, |(2 * ν n).re - 2 * ((n + k₀ : ℕ) : ℝ) * Real.pi| < 1 / 2 := fun n ↦ by
    have h1 := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp (hball n))
    rw [Complex.sub_re, asymptoticRoot_re, ite_eq_left_iff.mpr fun h ↦ absurd hε_pos h] at h1
    push_cast at h1 ⊢
    exact h1.trans_le hrad_re
  have him_bd : ∀ n : ℕ, |(2 * ν n).im - β₀| < β₀ / 2 := fun n ↦ by
    have h1 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.mp (hball n))
    rw [Complex.sub_im, asymptoticRoot_im, one_mul] at h1
    exact h1.trans_le hrad_im
  have hinj : Function.Injective ν := by
    intro n₁ n₂ heq
    by_contra hne
    have hd_eq : (2 * ν n₁).re = (2 * ν n₂).re := by rw [heq]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiff : 2 * Real.pi ≤ |2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi -
        2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi| := by
      have hsub : 2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi =
          (((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hne_z : (n₁ : ℤ) - (n₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (by omega)
      have hint_z : (1 : ℤ) ≤ |(n₁ : ℤ) - (n₂ : ℤ)| := Int.one_le_abs hne_z
      have hint : (1 : ℝ) ≤ |((n₁ : ℤ) - (n₂ : ℤ) : ℝ)| := by exact_mod_cast hint_z
      calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
        _ ≤ |((n₁ : ℤ) - (n₂ : ℤ) : ℝ)| * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hint (by positivity)
    have htri : |2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi| ≤
        |(2 * ν n₁).re - 2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi| +
        |(2 * ν n₂).re - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi| := by
      calc |2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi|
          = |(2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi - (2 * ν n₁).re) +
              ((2 * ν n₂).re - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi)| := by
              rw [hd_eq]; ring_nf
        _ ≤ |2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi - (2 * ν n₁).re| +
              |(2 * ν n₂).re - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi| := abs_add_le _ _
        _ = |(2 * ν n₁).re - 2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi| +
              |(2 * ν n₂).re - 2 * ((n₂ + k₀ : ℕ) : ℝ) * Real.pi| := by
              rw [abs_sub_comm (2 * ((n₁ + k₀ : ℕ) : ℝ) * Real.pi)]
    linarith [hre_bd n₁, hre_bd n₂]
  have him_lo : ∀ n : ℕ, β₀ / 4 < (ν n).im := fun n ↦ by
    have h := (abs_lt.mp (him_bd n)).1
    have h2 : (2 * ν n).im = 2 * (ν n).im := by simp
    linarith
  have him_hi : ∀ n : ℕ, (ν n).im < 3 * β₀ / 4 := fun n ↦ by
    have h := (abs_lt.mp (him_bd n)).2
    have h2 : (2 * ν n).im = 2 * (ν n).im := by simp
    linarith
  have him_abs : ∀ n : ℕ, |(ν n).im| ≤ β₀ := fun n ↦
    abs_le.mpr ⟨by linarith [him_lo n], by linarith [him_hi n]⟩
  let C₁ : ℝ := ((k₀ + 1 : ℕ) : ℝ) * Real.pi + 1 + β₀
  have hC₁_pos : 0 < C₁ := by positivity
  have hnorm_ν : ∀ n : ℕ, ‖ν n‖ ≤ C₁ * ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hre := abs_lt.mp (hre_bd n)
    have h2 : (2 * ν n).re = 2 * (ν n).re := by simp
    have hnn_pi : 0 ≤ ((n + k₀ : ℕ) : ℝ) * Real.pi :=
      mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
    have hre_abs : |(ν n).re| ≤ ((n + k₀ : ℕ) : ℝ) * Real.pi + 1 :=
      abs_le.mpr ⟨by linarith [hre.1, h2, hnn_pi], by linarith [hre.2, h2, hnn_pi]⟩
    have hnk : ((n + k₀ : ℕ) : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have : n + k₀ ≤ (k₀ + 1) * (n + 1) := by nlinarith
      exact_mod_cast this
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc ‖ν n‖
        ≤ |(ν n).re| + |(ν n).im| := Complex.norm_le_abs_re_add_abs_im (ν n)
      _ ≤ (((n + k₀ : ℕ) : ℝ) * Real.pi + 1) + β₀ := add_le_add hre_abs (him_abs n)
      _ ≤ (((k₀ + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * Real.pi +
            (1 + β₀) * ((n + 1 : ℕ) : ℝ) := by
            nlinarith [Real.pi_pos]
      _ = C₁ * ((n + 1 : ℕ) : ℝ) := by dsimp [C₁]; ring
  let δ : ℝ := Real.sinh (β₀ / 4)
  have hδ_pos : 0 < δ := Real.sinh_pos_iff.mpr (by positivity)
  let K : ℝ := Real.cosh β₀
  have hK_pos : 0 < K := Real.cosh_pos β₀
  have hsin_lo : ∀ n : ℕ, δ ≤ ‖Complex.sin (ν n)‖ := fun n ↦ by
    have hs : δ ≤ Real.sinh (ν n).im := Real.sinh_strictMono.monotone (him_lo n).le
    exact hs.trans ((le_abs_self _).trans (abs_sinh_im_le_norm_sin (ν n)))
  have hcos_lo : ∀ n : ℕ, δ ≤ ‖Complex.cos (ν n)‖ := fun n ↦ by
    have hs : δ ≤ Real.sinh (ν n).im := Real.sinh_strictMono.monotone (him_lo n).le
    exact hs.trans ((le_abs_self _).trans (abs_sinh_im_le_norm_cos (ν n)))
  have hsin_hi : ∀ n : ℕ, ‖Complex.sin (ν n)‖ ≤ K := fun n ↦ by
    have hc : Real.cosh (ν n).im ≤ Real.cosh β₀ :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg hβ₀_pos.le]
        exact him_abs n)
    exact (PaperLib.Complex.norm_sin_le_cosh_im (ν n)).trans hc
  have hcos_hi : ∀ n : ℕ, ‖Complex.cos (ν n)‖ ≤ K := fun n ↦ by
    have hc : Real.cosh (ν n).im ≤ Real.cosh β₀ :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg hβ₀_pos.le]
        exact him_abs n)
    exact (PaperLib.Complex.norm_cos_le_cosh_im (ν n)).trans hc
  have htan_bd : ∀ n : ℕ, ‖Complex.tan (ν n)‖ ≤ K / δ := fun n ↦ by
    rw [Complex.tan_eq_sin_div_cos, norm_div]
    exact div_le_div₀ hK_pos.le (hsin_hi n) hδ_pos (hcos_lo n)
  have htan_inv_bd : ∀ n : ℕ, ‖Complex.tan (ν n)‖⁻¹ ≤ K / δ := fun n ↦ by
    rw [Complex.tan_eq_sin_div_cos, norm_div, inv_div]
    exact div_le_div₀ hK_pos.le (hcos_hi n) hδ_pos (hsin_lo n)
  let C₂ : ℝ := (1 / 5 : ℝ) * C₁ * (K / δ)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hμ_bd : ∀ n : ℕ, ‖eigenvalueOfRoot (1 / 5) (ν n)‖ ≤ C₂ * ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [eigenvalueOfRoot_apply, norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5), div_eq_mul_inv]
    calc (1 / 5 : ℝ) * ‖ν n‖ * ‖Complex.tan (ν n)‖⁻¹
        ≤ (1 / 5 : ℝ) * (C₁ * ((n + 1 : ℕ) : ℝ)) * (K / δ) := by
            gcongr
            · exact hnorm_ν n
            · exact htan_inv_bd n
      _ = C₂ * ((n + 1 : ℕ) : ℝ) := by dsimp [C₂]; ring
  have hexp_bd : ∀ n : ℕ, Real.exp (-(eigenvalueOfRoot (1 / 5) (ν n)).re) ≤
      Real.exp C₂ * (Real.exp C₂) ^ n := fun n ↦ by
    have hre_le : -(eigenvalueOfRoot (1 / 5) (ν n)).re ≤ C₂ * ((n + 1 : ℕ) : ℝ) :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hμ_bd n))
    calc Real.exp (-(eigenvalueOfRoot (1 / 5) (ν n)).re)
        ≤ Real.exp (C₂ * ((n + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hre_le
      _ = Real.exp (C₂ + C₂ * (n : ℝ)) := by push_cast; ring_nf
      _ = Real.exp C₂ * Real.exp ((n : ℝ) * C₂) := by rw [Real.exp_add]; ring_nf
      _ = Real.exp C₂ * (Real.exp C₂) ^ n := by rw [Real.exp_nat_mul]
  let C_tot : ℝ := Real.exp C₂ * (1 + C₂) * (1 + 5 * (K / δ)) * (1 + C₁) * Real.cosh (2 * β₀)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  let r : ℝ := (8 * Real.exp C₂)⁻¹
  have hr_pos : 0 < r := by positivity
  let c₀ : ℕ → ℂ := fun n ↦ (r : ℂ) ^ n
  have hc₀_ne : ∀ n : ℕ, c₀ n ≠ 0 := fun n ↦ pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hc₀_norm : ∀ n : ℕ, ‖c₀ n‖ = r ^ n := fun n ↦ by
    dsimp [c₀]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hM_le : ∀ n : ℕ,
      ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot (1 / 5) (ν n)).re) *
        (1 + ‖eigenvalueOfRoot (1 / 5) (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / (1 / 5)) *
        (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|) ≤ C_tot * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpow2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hpow4 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hpow2 2
      have h24 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      exact hsq.trans_eq h24
    have h1μ : 1 + ‖eigenvalueOfRoot (1 / 5) (ν n)‖ ≤ (1 + C₂) * ((n + 1 : ℕ) : ℝ) := by
      calc 1 + ‖eigenvalueOfRoot (1 / 5) (ν n)‖
          ≤ 1 * ((n + 1 : ℕ) : ℝ) + C₂ * ((n + 1 : ℕ) : ℝ) := by
            gcongr
            · linarith
            · exact hμ_bd n
        _ = (1 + C₂) * ((n + 1 : ℕ) : ℝ) := by ring
    have h1tan : 1 + ‖Complex.tan (ν n)‖ / (1 / 5 : ℝ) ≤ 1 + 5 * (K / δ) := by
      have h5 := htan_bd n
      linarith
    have h1ν : 1 + ‖ν n‖ ≤ (1 + C₁) * ((n + 1 : ℕ) : ℝ) := by
      calc 1 + ‖ν n‖
          ≤ 1 * ((n + 1 : ℕ) : ℝ) + C₁ * ((n + 1 : ℕ) : ℝ) := by
            gcongr
            · linarith
            · exact hnorm_ν n
        _ = (1 + C₁) * ((n + 1 : ℕ) : ℝ) := by ring
    have hcosh : Real.cosh (2 * |(ν n).im|) ≤ Real.cosh (2 * β₀) := by
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * |(ν n).im|),
        abs_of_nonneg (by positivity : 0 ≤ 2 * β₀)]
      linarith [him_abs n]
    have hr_half : r * (4 * Real.exp C₂) = (1 / 2 : ℝ) := by
      dsimp [r]
      have he : Real.exp C₂ ≠ 0 := (Real.exp_pos C₂).ne'
      field_simp
      norm_num
    calc ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot (1 / 5) (ν n)).re) *
          (1 + ‖eigenvalueOfRoot (1 / 5) (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / (1 / 5)) *
          (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|)
        ≤ r ^ n * (Real.exp C₂ * (Real.exp C₂) ^ n) *
            ((1 + C₂) * ((n + 1 : ℕ) : ℝ)) * (1 + 5 * (K / δ)) *
            ((1 + C₁) * ((n + 1 : ℕ) : ℝ)) * Real.cosh (2 * β₀) := by
            rw [hc₀_norm n]
            gcongr
            exact hexp_bd n
      _ = C_tot * (((n + 1 : ℕ) : ℝ) ^ 2 * (r ^ n * (Real.exp C₂) ^ n)) := by
            dsimp [C_tot]; ring
      _ ≤ C_tot * ((4 : ℝ) ^ n * (r ^ n * (Real.exp C₂) ^ n)) := by gcongr
      _ = C_tot * (r * (4 * Real.exp C₂)) ^ n := by
            rw [mul_pow, mul_pow]; ring
      _ = C_tot * (1 / 2 : ℝ) ^ n := by rw [hr_half]
  have hM : Summable (fun n : ℕ ↦ ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot (1 / 5) (ν n)).re) *
      (1 + ‖eigenvalueOfRoot (1 / 5) (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / (1 / 5)) *
      (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) hM_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_tot)
    positivity
  have hroots : ∀ n, InRootHalfPlane (ν n) ∧ transcendentalEq 1 (1 / 5) (ν n) = 0 := fun n ↦
    let h := hcplx (n + k₀) (Nat.le_add_left k₀ n)
    ⟨h.1, h.2.2.1⟩
  have hden : ∀ n, leftNormDenom 1 (1 / 5) (star (ν n)) ≠ 0 := fun n ↦
    (hcplx (n + k₀) (Nat.le_add_left k₀ n)).2.2.2.2.2.2.2.2.2.1
  have hsol := mcvModalSeries_solvesDimensionlessMCV zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    hroots hM
  have hsol_iff := (solvesDimensionlessMCV_iff 1 (1 / 5)
    (fun x ↦ ∑' n, (c₀ n • rightEigenfn (1 / 5) (ν n) x).1)
    (fun x ↦ ∑' n, (c₀ n • rightEigenfn (1 / 5) (ν n) x).2)
    (fun t x ↦ (mcvModalSeries (1 / 5) ν c₀ t x).1)
    (fun t x ↦ (mcvModalSeries (1 / 5) ν c₀ t x).2)).mp hsol
  have hΨ₀_cont : ContinuousOn (fun x ↦ mcvModalSeries (1 / 5) ν c₀ 0 x) (Icc 0 1) :=
    (show DifferentiableOn ℝ (fun x ↦ (mcvModalSeries (1 / 5) ν c₀ 0 x).1) (Icc 0 1) from
      fun x hx ↦ (hsol_iff.1 0 le_rfl x hx).2.2.1).continuousOn.prodMk
      (show DifferentiableOn ℝ (fun x ↦ (mcvModalSeries (1 / 5) ν c₀ 0 x).2) (Icc 0 1) from
        fun x hx ↦ (hsol_iff.1 0 le_rfl x hx).2.2.2.1).continuousOn
  have hmem := memLp_of_continuousOn 1 hΨ₀_cont
  have hcoeff : ∀ m, c₀ m = initialCoeff 1 (1 / 5) (star (ν m))
      (fun x ↦ (mcvModalSeries (1 / 5) ν c₀ 0 x).1)
      (fun x ↦ (mcvModalSeries (1 / 5) ν c₀ 0 x).2) := fun m ↦
    mcvModalSeries_coeff_eq_initialCoeff zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5) hinj hroots
      hden hM hmem.1 hmem.2 (Filter.Eventually.of_forall fun _ ↦ rfl) m
  exact ⟨ν, c₀, hinj, hroots, hden, hc₀_ne, hM, hsol, hcoeff⟩

end Papers.arxiv_2608_13164

end
