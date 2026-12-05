module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: India J. Allan, Dmitriy Y. Anistratov,
   "Second-Moment Method for Transport Problems with Anisotropic Scattering", arXiv:2607.03967,
   https://arxiv.org/abs/2607.03967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2607_03967.ContinuousNSM
public import Papers.arxiv_2607_03967.LLDDiscretization
public import Papers.arxiv_2607_03967.LLDEquivalence
public import Papers.arxiv_2607_03967.SphericalScattering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Benchmark Witness and Double-$S_N$ Gauss–Legendre Quadrature

Formalizes the numerical test configuration from Section 4 of `arXiv:2607.03967v2` (*"Second-Moment
Method for Transport Problems with Anisotropic Scattering"* by India J. Allan and Dmitriy Y.
Anistratov) and establishes joint non-vacuity of the continuous and discrete NSM equivalence
theorems on a forward-peaked degree-$10$ scattering phase function with non-vanishing $P_2$
residual:

- **Forward-peaked degree-$10$ phase function**: normalized phase function
  $f_s(\mu_0) = \frac{11}{4096\pi}(1 + \mu_0)^{10}$, exact Legendre moments
  $f_{s,0} = 1$, $f_{s,1} = \frac{5}{6}$, $f_{s,2} = \frac{15}{26}$, and non-vanishing
  truncated $P_2$ residual $f_s^*(-1) = -\frac{9}{26\pi} \ne 0$.
- **Double-$S_N$ and double-$S_8$ Gauss–Legendre quadratures**: composite $2(M+1)$-point
  half-range Gauss–Legendre quadrature rules `doubleGaussLegendre` on $[-1, 0] \cup [0, 1]$ exact
  on polynomials of degree $\le 2M + 1$, specialization to the $16$-ordinate double-$S_8$ rule
  `doubleS8Quadrature`, polynomial degree preservation under azimuthal averaging
  `azimuthalAvg_poly_exists`, and exact residual annihilation
  `quadratureVanishesResidual_doubleS8_forwardPeaked`.
- **Uniform $10$-cell mesh and joint continuous/discrete NSM witnesses**: uniform slab mesh
  `section4Mesh` ($n_x = 10$ on $[0, 1]$) and joint witnesses
  `benchmark_section4_continuous_witness` and `benchmark_section4_doubleS8_witness` satisfying the
  direct BTE, high-order NSM, LOSM, outer fixed-point iteration, residual orthogonality, and
  non-zero scalar-flux hypotheses of `continuousNSM_iff_bte` and `discreteNSM_iff_discreteBTE` in
  standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03967.forwardPeakedPhase`,
  `Papers.arxiv_2607_03967.forwardPeakedPhase_nonneg`,
  `Papers.arxiv_2607_03967.phaseLegendreCoeff_forwardPeakedPhase_zero`,
  `Papers.arxiv_2607_03967.phaseLegendreCoeff_forwardPeakedPhase_one`,
  `Papers.arxiv_2607_03967.phaseLegendreCoeff_forwardPeakedPhase_two`,
  `Papers.arxiv_2607_03967.phaseResidual_forwardPeakedPhase_ne_zero`.
- `Papers.arxiv_2607_03967.doubleGaussLegendre`,
  `Papers.arxiv_2607_03967.doubleGaussLegendre_exact_poly`,
  `Papers.arxiv_2607_03967.doubleS8Quadrature`,
  `Papers.arxiv_2607_03967.azimuthalAvg_poly_exists`,
  `Papers.arxiv_2607_03967.quadratureVanishesResidual_of_natDegree`,
  `Papers.arxiv_2607_03967.quadratureVanishesResidual_doubleS8_forwardPeaked`.
- `Papers.arxiv_2607_03967.section4Mesh`,
  `Papers.arxiv_2607_03967.benchmark_section4_continuous_witness`,
  `Papers.arxiv_2607_03967.benchmark_section4_doubleS8_witness`.

## Source correspondence

- `arXiv:2607.03967v2`, Section 4 (*Numerical Results*), slab $[0, 1]$, $c = 0.5$, $\sigma_t = 1$,
  $f_s(\mu_0) \propto (1 + \mu_0)^{10}$ ($f_{s,0} = 1$, $f_{s,1} = 5/6$, $f_{s,2} = 15/26$),
  $n_x = 10$ uniform mesh, and double-$S_8$ Gauss–Legendre quadrature ($n_\mu = 16$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Polynomial Real

namespace Papers.arxiv_2607_03967

section IntegrationHelpers

private theorem integral_pow_Icc (n : ℕ) :
    ∫ μ in (-1 : ℝ)..1, μ ^ n = (1 ^ (n + 1) - (-1 : ℝ) ^ (n + 1)) / (n + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (n + 1)) (x ^ n) x := by
    intro x
    have hp := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    refine hp.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp [hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hderiv x) (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  ring

private theorem integral_id_Icc : ∫ μ in (-1 : ℝ)..1, μ = 0 := by
  simp

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x := by
  rw [show (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k from
    funext fun x ↦ by conv_lhs => rw [p.as_sum_range_C_mul_X_pow]; simp [Polynomial.eval_finsetSum]]
  fun_prop

private theorem integral_one_add_pow_Icc (k : ℕ) :
    ∫ μ₀ in (-1 : ℝ)..1, (1 + μ₀) ^ k = (2 : ℝ) ^ (k + 1) / (k + 1) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (k + 1) / (k + 1)) ((1 + x) ^ k) x := by
    intro x
    have hp := ((hasDerivAt_pow (k + 1) (1 + x)).comp x ((hasDerivAt_id x).const_add 1)).div_const
      ((k : ℝ) + 1)
    refine hp.congr_deriv ?_
    simp only [Nat.add_sub_cancel, mul_one]
    push_cast
    field_simp [hk1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hderiv x) (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  norm_num

private theorem integral_cos_pow_odd_two_pi (r : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ (2 * r + 1) = 0 := by
  have hcont : Continuous fun θ : ℝ ↦ Real.cos θ ^ (2 * r + 1) :=
    Real.continuous_cos.pow (2 * r + 1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 π)
    (hcont.intervalIntegrable (μ := volume) π (2 * π))
  have hshift := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ Real.cos θ ^ (2 * r + 1)) π (a := (0 : ℝ)) (b := π)
  rw [zero_add, show π + π = 2 * π by ring] at hshift
  have hneg : ∫ θ in (0 : ℝ)..π, Real.cos (θ + π) ^ (2 * r + 1) =
      -∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * r + 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_add_pi, Odd.neg_pow ⟨r, rfl⟩]
  rw [← hsplit, ← hshift, hneg, add_neg_cancel]

end IntegrationHelpers

section ForwardPeakedPhaseFunction

/-- Normalized forward-peaked degree-$10$ scattering phase function
$f_s(\mu_0) = \frac{11}{4096\pi}(1 + \mu_0)^{10}$ on $[-1, 1]$. -/
def forwardPeakedPhase (μ₀ : ℝ) : ℝ :=
  (11 / (4096 * π)) * (1 + μ₀) ^ 10

/-- Definitional unfolding of `forwardPeakedPhase`. -/
theorem forwardPeakedPhase_def (μ₀ : ℝ) :
    forwardPeakedPhase μ₀ = (11 / (4096 * π)) * (1 + μ₀) ^ 10 :=
  rfl

/-- Continuity of `forwardPeakedPhase` on `ℝ`. -/
@[fun_prop]
theorem continuous_forwardPeakedPhase : Continuous forwardPeakedPhase := by
  rw [show forwardPeakedPhase = fun μ₀ : ℝ ↦ (11 / (4096 * π)) * (1 + μ₀) ^ 10 from
    funext forwardPeakedPhase_def]
  fun_prop

/-- Non-negativity of `forwardPeakedPhase` on `[-1, 1]`. -/
theorem forwardPeakedPhase_nonneg :
    ∀ μ₀ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ forwardPeakedPhase μ₀ := by
  intro μ₀ hμ₀
  rw [forwardPeakedPhase_def]
  have h1 : 0 ≤ 1 + μ₀ := by linarith [hμ₀.1]
  positivity

/-- Zeroth Legendre moment of `forwardPeakedPhase`: $f_{s,0} = 1$. -/
theorem phaseLegendreCoeff_forwardPeakedPhase_zero :
    phaseLegendreCoeff forwardPeakedPhase 0 = 1 := by
  rw [phaseLegendreCoeff_def]
  simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one, forwardPeakedPhase_def]
  rw [intervalIntegral.integral_const_mul, integral_one_add_pow_Icc 10]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- First Legendre moment of `forwardPeakedPhase`: $f_{s,1} = \frac{5}{6}$. -/
theorem phaseLegendreCoeff_forwardPeakedPhase_one :
    phaseLegendreCoeff forwardPeakedPhase 1 = 5 / 6 := by
  rw [phaseLegendreCoeff_def]
  simp only [Polynomial.legendre_one, Polynomial.eval_X, forwardPeakedPhase_def]
  have hexp : ∀ μ₀ : ℝ, (11 / (4096 * π)) * (1 + μ₀) ^ 10 * μ₀ =
      (11 / (4096 * π)) * ((1 + μ₀) ^ 11 - (1 + μ₀) ^ 10) := by
    intro μ₀
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
    integral_one_add_pow_Icc 11, integral_one_add_pow_Icc 10]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Second Legendre moment of `forwardPeakedPhase`: $f_{s,2} = \frac{15}{26}$. -/
theorem phaseLegendreCoeff_forwardPeakedPhase_two :
    phaseLegendreCoeff forwardPeakedPhase 2 = 15 / 26 := by
  rw [phaseLegendreCoeff_def]
  simp only [Polynomial.legendre_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, forwardPeakedPhase_def]
  have hexp : ∀ μ₀ : ℝ,
      (11 / (4096 * π)) * (1 + μ₀) ^ 10 * ((3 / 2 : ℝ) * μ₀ ^ 2 - 1 / 2) =
        (11 / (4096 * π)) *
          ((3 / 2 : ℝ) * (1 + μ₀) ^ 12 - 3 * (1 + μ₀) ^ 11 + (1 + μ₀) ^ 10) := by
    intro μ₀
    ring
  simp_rw [hexp]
  have hi12 : IntervalIntegrable (fun μ₀ : ℝ ↦ (3 / 2 : ℝ) * (1 + μ₀) ^ 12) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hi11 : IntervalIntegrable (fun μ₀ : ℝ ↦ (3 : ℝ) * (1 + μ₀) ^ 11) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hi10 : IntervalIntegrable (fun μ₀ : ℝ ↦ (1 + μ₀) ^ 10) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi12.sub hi11) hi10,
    intervalIntegral.integral_sub hi12 hi11, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_add_pow_Icc 12,
    integral_one_add_pow_Icc 11, integral_one_add_pow_Icc 10]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Exact value of the truncated $P_2$ residual of `forwardPeakedPhase` at $\mu_0 = -1$:
$f_s^*(-1) = -\frac{9}{26\pi}$. -/
theorem phaseResidual_forwardPeakedPhase_neg_one :
    phaseResidual forwardPeakedPhase (-1) = -(9 / (26 * π)) := by
  rw [phaseResidual_def, forwardPeakedPhase_def,
    phaseLegendreCoeff_forwardPeakedPhase_zero,
    phaseLegendreCoeff_forwardPeakedPhase_one,
    phaseLegendreCoeff_forwardPeakedPhase_two]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Non-vanishing of the truncated $P_2$ residual of `forwardPeakedPhase` on `[-1, 1]`,
demonstrating genuine degree-$10$ anisotropy beyond quadratic ($P_2$) scattering. -/
theorem phaseResidual_forwardPeakedPhase_ne_zero :
    ∃ μ₀ ∈ Set.Icc (-1 : ℝ) 1, phaseResidual forwardPeakedPhase μ₀ ≠ 0 := by
  refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [phaseResidual_forwardPeakedPhase_neg_one]
  exact neg_ne_zero.mpr (by positivity)

end ForwardPeakedPhaseFunction

section DoubleGaussLegendreQuadrature

private theorem sum_fin_two_mul {M : ℕ} (f : Fin (2 * (M + 1)) → ℝ) :
    (∑ m : Fin (2 * (M + 1)), f m) =
      (∑ j : Fin (M + 1), f ⟨j.val, by omega⟩) +
        ∑ j : Fin (M + 1), f ⟨M + 1 + j.val, by omega⟩ := by
  have h2 : 2 * (M + 1) = (M + 1) + (M + 1) := by omega
  rw [← Fintype.sum_equiv (Fin.castOrderIso h2.symm).toEquiv
      (fun k ↦ f (k.cast h2.symm)) f (fun _ ↦ rfl),
    Fin.sum_univ_add]
  rfl

private theorem sum_doubleGL_eq (M : ℕ) (f : ℝ → ℝ) :
    (∑ m : Fin (2 * (M + 1)),
        (if hm : m.val < M + 1 then
          (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val, hm⟩
        else
          (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val - (M + 1), by omega⟩) *
        f (if hm : m.val < M + 1 then
          (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val, hm⟩ - 1
        else
          (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val - (M + 1), by omega⟩)) =
      (Quadrature.gaussLegendreUnitRule M).evalInterval (-1) 1 f +
        (Quadrature.gaussLegendreUnitRule M).evalInterval 0 1 f := by
  rw [sum_fin_two_mul]
  have hleft : (∑ j : Fin (M + 1),
      (if hm : (⟨j.val, by omega⟩ : Fin (2 * (M + 1))).val < M + 1 then
        (Quadrature.gaussLegendreUnitRule M).weights ⟨j.val, hm⟩
      else
        (Quadrature.gaussLegendreUnitRule M).weights ⟨j.val - (M + 1), by omega⟩) *
      f (if hm : (⟨j.val, by omega⟩ : Fin (2 * (M + 1))).val < M + 1 then
        (Quadrature.gaussLegendreUnitRule M).nodes ⟨j.val, hm⟩ - 1
      else
        (Quadrature.gaussLegendreUnitRule M).nodes ⟨j.val - (M + 1), by omega⟩)) =
      (Quadrature.gaussLegendreUnitRule M).evalInterval (-1) 1 f := by
    rw [Quadrature.UnitRule.evalInterval_apply, one_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [dite_eq_left j.isLt, dite_eq_left j.isLt, smul_eq_mul, neg_add_eq_sub, one_mul]
  have hright : (∑ j : Fin (M + 1),
      (if hm : (⟨M + 1 + j.val, by omega⟩ : Fin (2 * (M + 1))).val < M + 1 then
        (Quadrature.gaussLegendreUnitRule M).weights ⟨M + 1 + j.val, hm⟩
      else
        (Quadrature.gaussLegendreUnitRule M).weights
          ⟨M + 1 + j.val - (M + 1), by omega⟩) *
      f (if hm : (⟨M + 1 + j.val, by omega⟩ : Fin (2 * (M + 1))).val < M + 1 then
        (Quadrature.gaussLegendreUnitRule M).nodes ⟨M + 1 + j.val, hm⟩ - 1
      else
        (Quadrature.gaussLegendreUnitRule M).nodes
          ⟨M + 1 + j.val - (M + 1), by omega⟩)) =
      (Quadrature.gaussLegendreUnitRule M).evalInterval 0 1 f := by
    rw [Quadrature.UnitRule.evalInterval_apply, one_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (M + 1 + j.val < M + 1) := by omega
    have hidx : (⟨M + 1 + j.val - (M + 1), by omega⟩ : Fin (M + 1)) = j :=
      Fin.ext (by simp)
    dsimp only
    rw [dite_eq_right hnot, dite_eq_right hnot, hidx, smul_eq_mul, zero_add, one_mul]
  rw [hleft, hright]

private theorem sum_doubleGL_poly (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * M + 1) :
    (∑ m : Fin (2 * (M + 1)),
        (if hm : m.val < M + 1 then
          (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val, hm⟩
        else
          (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val - (M + 1), by omega⟩) *
        p.eval (if hm : m.val < M + 1 then
          (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val, hm⟩ - 1
        else
          (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val - (M + 1), by omega⟩)) =
      ∫ t in (-1 : ℝ)..1, p.eval t := by
  have hex := Quadrature.isExactOfDegree_gaussLegendreUnitRule M
  rw [sum_doubleGL_eq M (fun t ↦ p.eval t), hex.evalInterval_poly (-1) 1 hp,
    hex.evalInterval_poly 0 1 hp]
  norm_num only
  exact intervalIntegral.integral_add_adjacent_intervals
    ((poly_eval_continuous p).intervalIntegrable (-1) 0)
    ((poly_eval_continuous p).intervalIntegrable 0 1)

/-- Composite $2(M + 1)$-point double-$S_{M+1}$ Gauss–Legendre angular quadrature on
$[-1, 0] \cup [0, 1]$ for `1 ≤ M`. -/
def doubleGaussLegendre (M : ℕ) (hM : 1 ≤ M) : AngularQuadrature where
  nmu := 2 * (M + 1)
  mu m :=
    if hm : m.val < M + 1 then
      (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val, hm⟩ - 1
    else
      (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val - (M + 1), by omega⟩
  weight m :=
    if hm : m.val < M + 1 then
      (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val, hm⟩
    else
      (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val - (M + 1), by omega⟩
  mu_mem_Icc m := by
    split_ifs with hm
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo M ⟨m.val, hm⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo M ⟨m.val - (M + 1), by omega⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  mu_ne_zero m := by
    split_ifs with hm
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo M ⟨m.val, hm⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      linarith [hmem.2]
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo M ⟨m.val - (M + 1), by omega⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      linarith [hmem.1]
  weight_pos m := by
    have hpos :=
      (Quadrature.UnitRule.isPositive_iff _).mp (Quadrature.isPositive_gaussLegendreUnitRule M)
    split_ifs with hm <;> exact hpos _
  sum_weight_eq := by
    have h0 := sum_doubleGL_poly M (p := 1) (by simp)
    simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const,
      sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul] at h0
    exact h0
  sum_weight_mul_mu_eq := by
    have hdeg1 : (Polynomial.X : ℝ[X]).natDegree ≤ 2 * M + 1 :=
      Polynomial.natDegree_X_le.trans (by omega)
    have h1 := sum_doubleGL_poly M hdeg1
    simp only [Polynomial.eval_X] at h1
    rw [h1, integral_id_Icc]
  sum_weight_mul_mu_sq_eq := by
    have hdeg2 : (Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 * M + 1 := by
      have h : (Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 * (Polynomial.X : ℝ[X]).natDegree :=
        Polynomial.natDegree_pow_le
      have hx : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have h2 := sum_doubleGL_poly M hdeg2
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h2
    rw [h2, integral_pow_Icc 2]
    norm_num
  sum_weight_mul_mu_cube_eq := by
    have hdeg3 : (Polynomial.X ^ 3 : ℝ[X]).natDegree ≤ 2 * M + 1 := by
      have h : (Polynomial.X ^ 3 : ℝ[X]).natDegree ≤ 3 * (Polynomial.X : ℝ[X]).natDegree :=
        Polynomial.natDegree_pow_le
      have hx : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have h3 := sum_doubleGL_poly M hdeg3
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h3
    rw [h3, integral_pow_Icc 3]
    norm_num

/-- Node count of `doubleGaussLegendre M hM` equals `2 * (M + 1)`. -/
@[simp]
theorem doubleGaussLegendre_nmu (M : ℕ) (hM : 1 ≤ M) :
    (doubleGaussLegendre M hM).nmu = 2 * (M + 1) :=
  rfl

/-- Ordinate cosine of `doubleGaussLegendre M hM` at index `m`. -/
theorem doubleGaussLegendre_mu (M : ℕ) (hM : 1 ≤ M)
    (m : Fin (doubleGaussLegendre M hM).nmu) :
    (doubleGaussLegendre M hM).mu m =
      if hm : m.val < M + 1 then
        (Quadrature.gaussLegendreUnitRule M).nodes ⟨m.val, hm⟩ - 1
      else
        (Quadrature.gaussLegendreUnitRule M).nodes
          ⟨m.val - (M + 1), by have hm_lt : m.val < 2 * (M + 1) := m.isLt; omega⟩ :=
  rfl

/-- Quadrature weight of `doubleGaussLegendre M hM` at index `m`. -/
theorem doubleGaussLegendre_weight (M : ℕ) (hM : 1 ≤ M)
    (m : Fin (doubleGaussLegendre M hM).nmu) :
    (doubleGaussLegendre M hM).weight m =
      if hm : m.val < M + 1 then
        (Quadrature.gaussLegendreUnitRule M).weights ⟨m.val, hm⟩
      else
        (Quadrature.gaussLegendreUnitRule M).weights
          ⟨m.val - (M + 1), by have hm_lt : m.val < 2 * (M + 1) := m.isLt; omega⟩ :=
  rfl

/-- Polynomial exactness of `doubleGaussLegendre M hM`: exact on all real polynomials of degree
at most `2 * M + 1` over `[-1, 1]`. -/
theorem doubleGaussLegendre_exact_poly (M : ℕ) (hM : 1 ≤ M) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * M + 1) :
    ∑ m : Fin (doubleGaussLegendre M hM).nmu,
        (doubleGaussLegendre M hM).weight m * p.eval ((doubleGaussLegendre M hM).mu m) =
      ∫ t in (-1 : ℝ)..1, p.eval t :=
  sum_doubleGL_poly M hp

/-- $16$-ordinate double-$S_8$ Gauss–Legendre angular quadrature on $[-1, 0] \cup [0, 1]$
($M = 7$, exact on polynomials up to degree $15$). -/
def doubleS8Quadrature : AngularQuadrature :=
  doubleGaussLegendre 7 (by omega)

/-- Definitional unfolding of `doubleS8Quadrature`. -/
theorem doubleS8Quadrature_def :
    doubleS8Quadrature = doubleGaussLegendre 7 (by omega) :=
  rfl

/-- Node count of `doubleS8Quadrature` equals $16$. -/
@[simp]
theorem doubleS8Quadrature_nmu : doubleS8Quadrature.nmu = 16 :=
  rfl

/-- Polynomial exactness of `doubleS8Quadrature`: exact on all real polynomials of degree at most
$15$ over `[-1, 1]`. -/
theorem doubleS8Quadrature_exact_poly {p : ℝ[X]} (hp : p.natDegree ≤ 15) :
    ∑ m : Fin doubleS8Quadrature.nmu,
        doubleS8Quadrature.weight m * p.eval (doubleS8Quadrature.mu m) =
      ∫ t in (-1 : ℝ)..1, p.eval t :=
  doubleGaussLegendre_exact_poly 7 (by omega) hp

/-- Symmetry of the azimuthal average kernel under exchanging incoming and outgoing polar
cosines: `azimuthalAvg g μ' μ = azimuthalAvg g μ μ'`. -/
theorem azimuthalAvg_comm (g : ℝ → ℝ) (μ' μ : ℝ) :
    azimuthalAvg g μ' μ = azimuthalAvg g μ μ' := by
  rw [azimuthalAvg_eq_single_integral, azimuthalAvg_eq_single_integral]
  refine intervalIntegral.integral_congr fun γ' _ ↦ ?_
  rw [scatteringCos_def, scatteringCos_def, mul_comm (1 - μ ^ 2) (1 - μ' ^ 2), mul_comm μ μ']

private def azimPowTerm (k : ℕ) (μ' : ℝ) (j : ℕ) : ℝ[X] :=
  if Even j then
    Polynomial.C ((Nat.choose k j : ℝ) * (1 - μ' ^ 2) ^ (j / 2) * μ' ^ (k - j) *
      ∫ γ' in (0 : ℝ)..(2 * π), Real.cos γ' ^ j) *
      (1 - Polynomial.X ^ 2) ^ (j / 2) * Polynomial.X ^ (k - j)
  else 0

private theorem natDegree_azimPowTerm (k j : ℕ) (hj : j ≤ k) (μ' : ℝ) :
    (azimPowTerm k μ' j).natDegree ≤ k := by
  dsimp only [azimPowTerm]
  split_ifs with heven
  · rcases heven with ⟨r, hr⟩
    have hr2 : j / 2 = r := by omega
    rw [hr2]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.C ((Nat.choose k j : ℝ) * (1 - μ' ^ 2) ^ r * μ' ^ (k - j) *
        ∫ γ' in (0 : ℝ)..(2 * π), Real.cos γ' ^ j) *
        (1 - Polynomial.X ^ 2) ^ r).natDegree ≤ 2 * r := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_pow_le.trans ?_
      have hsub : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left r hsub).trans (by omega)
    have h2 : (Polynomial.X ^ (k - j) : ℝ[X]).natDegree ≤ k - j :=
      Polynomial.natDegree_pow_le.trans (by simp)
    omega
  · simp

private theorem eval_azimPowTerm (k j : ℕ) {μ' μ : ℝ}
    (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    (azimPowTerm k μ' j).eval μ =
      ((Nat.choose k j : ℝ) * Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) ^ j *
        (μ * μ') ^ (k - j)) * ∫ γ' in (0 : ℝ)..(2 * π), Real.cos γ' ^ j := by
  dsimp only [azimPowTerm]
  split_ifs with heven
  · rcases heven with ⟨r, hr⟩
    have hr2 : j / 2 = r := by omega
    have hj_eq : j = 2 * r := by omega
    have hS_sq : Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) ^ 2 = (1 - μ ^ 2) * (1 - μ' ^ 2) :=
      Real.sq_sqrt (mul_nonneg (by nlinarith [hμ.1, hμ.2]) (by nlinarith [hμ'.1, hμ'.2]))
    have hS_pow : Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) ^ j =
        (1 - μ ^ 2) ^ r * (1 - μ' ^ 2) ^ r := by
      rw [hj_eq, pow_mul, hS_sq, mul_pow]
    rw [hr2, hS_pow, mul_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    ring
  · rcases Nat.not_even_iff_odd.mp heven with ⟨r, rfl⟩
    rw [integral_cos_pow_odd_two_pi r, mul_zero, Polynomial.eval_zero]

private def azimPowPoly (k : ℕ) (μ' : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), azimPowTerm k μ' j

private theorem natDegree_azimPowPoly (k : ℕ) (μ' : ℝ) :
    (azimPowPoly k μ').natDegree ≤ k :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    natDegree_azimPowTerm k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) μ'

private theorem azimuthalAvg_pow_eq (k : ℕ) {μ' μ : ℝ}
    (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun μ₀ ↦ μ₀ ^ k) μ' μ = (azimPowPoly k μ').eval μ := by
  rw [azimuthalAvg_eq_single_integral]
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have hexp : ∀ γ' : ℝ, scatteringCos μ μ' 0 γ' ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * S ^ j * (μ * μ') ^ (k - j)) * Real.cos γ' ^ j := by
    intro γ'
    rw [scatteringCos_def, zero_sub, Real.cos_neg, mul_comm (Real.cos γ') S, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  have hint : ∀ j ∈ Finset.range (k + 1), IntervalIntegrable
      (fun γ' : ℝ ↦ ((Nat.choose k j : ℝ) * S ^ j * (μ * μ') ^ (k - j)) * Real.cos γ' ^ j)
      volume 0 (2 * π) := fun j _ ↦
    (continuous_const.mul (Real.continuous_cos.pow j)).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_finsetSum hint]
  simp only [azimPowPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, eval_azimPowTerm k j hμ' hμ]

private theorem azimuthalAvg_sum_monomials (s : Finset ℕ) (c : ℕ → ℝ) (μ' μ : ℝ) :
    azimuthalAvg (fun μ₀ ↦ ∑ k ∈ s, c k * μ₀ ^ k) μ' μ =
      ∑ k ∈ s, c k * azimuthalAvg (fun μ₀ ↦ μ₀ ^ k) μ' μ := by
  simp_rw [azimuthalAvg_eq_single_integral]
  have hsc : Continuous fun γ' : ℝ ↦ scatteringCos μ μ' 0 γ' := by
    rw [show (fun γ' : ℝ ↦ scatteringCos μ μ' 0 γ') =
        fun γ' : ℝ ↦ Real.cos (0 - γ') * Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) + μ * μ' from
      funext (scatteringCos_def μ μ' 0)]
    fun_prop
  have hint : ∀ k ∈ s, IntervalIntegrable
      (fun γ' : ℝ ↦ c k * scatteringCos μ μ' 0 γ' ^ k) volume 0 (2 * π) := fun k _ ↦
    (continuous_const.mul (hsc.pow k)).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- **Polynomial degree preservation under azimuthal averaging**: for every real polynomial `q` and
incoming polar cosine `μ' ∈ [-1, 1]`, there exists a real polynomial `p` with
`p.natDegree ≤ q.natDegree` agreeing with `μ ↦ azimuthalAvg (fun μ₀ ↦ q.eval μ₀) μ' μ` on
`[-1, 1]`. -/
theorem azimuthalAvg_poly_exists (q : ℝ[X]) {μ' : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ p : ℝ[X], p.natDegree ≤ q.natDegree ∧
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, azimuthalAvg (fun μ₀ ↦ q.eval μ₀) μ' μ = p.eval μ := by
  let p : ℝ[X] := ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff k) * azimPowPoly k μ'
  refine ⟨p, ?_, fun μ hμ ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_azimPowPoly k μ').trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  · have hq_eval : ∀ μ₀ : ℝ,
        q.eval μ₀ = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * μ₀ ^ k := fun μ₀ ↦ by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum]
    simp_rw [hq_eval, azimuthalAvg_sum_monomials]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [azimuthalAvg_pow_eq k hμ' hμ]

/-- **Exact residual annihilation for polynomial phase functions**: if `fs` agrees with a
polynomial `q : ℝ[X]` satisfying `max q.natDegree 2 + 1 ≤ 2 * M + 1` (`1 ≤ M`), then
`doubleGaussLegendre M hM` annihilates the truncated $P_2$ scattering residual `phaseResidual fs`
in both its $0$-th and $1$-st discrete angular moments. -/
theorem quadratureVanishesResidual_of_natDegree {M nx : ℕ} (hM : 1 ≤ M) {q : ℝ[X]}
    (hq : max q.natDegree 2 + 1 ≤ 2 * M + 1) {fs : ℝ → ℝ} (hfs : ∀ μ₀, fs μ₀ = q.eval μ₀) :
    QuadratureVanishesResidual (doubleGaussLegendre M hM) (fun _ : Fin nx ↦ fs) := by
  have hfs_cont : Continuous fs :=
    (poly_eval_continuous q).congr fun μ₀ ↦ (hfs μ₀).symm
  let r : ℝ[X] := q - Polynomial.C (1 / (4 * π)) *
    (Polynomial.C (phaseLegendreCoeff fs 0) +
      Polynomial.C (3 * phaseLegendreCoeff fs 1) * Polynomial.X +
      Polynomial.C ((5 / 2) * phaseLegendreCoeff fs 2) * (Polynomial.C 3 * Polynomial.X ^ 2 - 1))
  have hr_eval : ∀ μ₀ : ℝ, phaseResidual fs μ₀ = r.eval μ₀ := fun μ₀ ↦ by
    rw [phaseResidual_def, hfs μ₀]
    simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  have hr_deg : r.natDegree ≤ max q.natDegree 2 := by
    have hx2 : (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by simp)))
        (by simp))
    have h2 : (Polynomial.C ((5 / 2) * phaseLegendreCoeff fs 2) *
        (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - 1) : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hx2
    have h1 : (Polynomial.C (3 * phaseLegendreCoeff fs 1) * Polynomial.X : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
    have h01 : (Polynomial.C (phaseLegendreCoeff fs 0) +
        Polynomial.C (3 * phaseLegendreCoeff fs 1) * Polynomial.X : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) h1)
    have h012 : (Polynomial.C (phaseLegendreCoeff fs 0) +
        Polynomial.C (3 * phaseLegendreCoeff fs 1) * Polynomial.X +
        Polynomial.C ((5 / 2) * phaseLegendreCoeff fs 2) *
          (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 - 1) : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h01 h2)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (le_max_left q.natDegree 2)
        ((Polynomial.natDegree_C_mul_le _ _).trans (h012.trans (le_max_right q.natDegree 2))))
  rw [QuadratureVanishesResidual_iff]
  intro _ m'
  have hμ' : (doubleGaussLegendre M hM).mu m' ∈ Set.Icc (-1 : ℝ) 1 :=
    (doubleGaussLegendre M hM).mu_mem_Icc m'
  obtain ⟨p, hp_deg, hp_eq⟩ := azimuthalAvg_poly_exists r hμ'
  have haz_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      azimuthalAvg (phaseResidual fs) ((doubleGaussLegendre M hM).mu m') μ = p.eval μ :=
    fun μ hμ ↦ by
      rw [show phaseResidual fs = fun μ₀ ↦ r.eval μ₀ from funext hr_eval, hp_eq μ hμ]
  refine ⟨?_, ?_⟩
  · have hp_le : p.natDegree ≤ 2 * M + 1 := hp_deg.trans (hr_deg.trans (by omega))
    have hsum0 : (∑ m : Fin (doubleGaussLegendre M hM).nmu,
        (doubleGaussLegendre M hM).weight m *
          azimuthalAvg (phaseResidual fs)
            ((doubleGaussLegendre M hM).mu m') ((doubleGaussLegendre M hM).mu m)) =
        ∑ m : Fin (doubleGaussLegendre M hM).nmu,
          (doubleGaussLegendre M hM).weight m * p.eval ((doubleGaussLegendre M hM).mu m) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [haz_eq ((doubleGaussLegendre M hM).mu m) ((doubleGaussLegendre M hM).mu_mem_Icc m)]
    have hint0 : ∫ μ in (-1 : ℝ)..1, p.eval μ =
        ∫ μ in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) ((doubleGaussLegendre M hM).mu m') μ :=
      intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hμ
        exact (haz_eq μ hμ).symm
    rw [hsum0, doubleGaussLegendre_exact_poly M hM hp_le, hint0]
    exact integral_azimuthalAvg_phaseResidual_eq_zero hfs_cont hμ'
  · have hxp_le : (Polynomial.X * p).natDegree ≤ 2 * M + 1 :=
      (Polynomial.natDegree_mul_le.trans
        (add_le_add Polynomial.natDegree_X_le (hp_deg.trans hr_deg))).trans (by omega)
    have hsum1 : (∑ m : Fin (doubleGaussLegendre M hM).nmu,
        (doubleGaussLegendre M hM).weight m * (doubleGaussLegendre M hM).mu m *
          azimuthalAvg (phaseResidual fs)
            ((doubleGaussLegendre M hM).mu m') ((doubleGaussLegendre M hM).mu m)) =
        ∑ m : Fin (doubleGaussLegendre M hM).nmu,
          (doubleGaussLegendre M hM).weight m *
            (Polynomial.X * p).eval ((doubleGaussLegendre M hM).mu m) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [haz_eq ((doubleGaussLegendre M hM).mu m) ((doubleGaussLegendre M hM).mu_mem_Icc m),
          Polynomial.eval_mul, Polynomial.eval_X]
        ring
    have hint1 : ∫ μ in (-1 : ℝ)..1, (Polynomial.X * p).eval μ =
        ∫ μ in (-1 : ℝ)..1,
          μ * azimuthalAvg (phaseResidual fs) ((doubleGaussLegendre M hM).mu m') μ :=
      intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hμ
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        rw [haz_eq μ hμ]
    rw [hsum1, doubleGaussLegendre_exact_poly M hM hxp_le, hint1]
    exact integral_mul_azimuthalAvg_phaseResidual_eq_zero hfs_cont hμ'

/-- The $16$-ordinate double-$S_8$ Gauss–Legendre quadrature `doubleS8Quadrature` annihilates the
truncated $P_2$ residual of the degree-$10$ forward-peaked phase function `forwardPeakedPhase`. -/
theorem quadratureVanishesResidual_doubleS8_forwardPeaked {nx : ℕ} :
    QuadratureVanishesResidual doubleS8Quadrature (fun _ : Fin nx ↦ forwardPeakedPhase) := by
  let q : ℝ[X] := Polynomial.C (11 / (4096 * π)) * (1 + Polynomial.X) ^ 10
  have hq_deg : max q.natDegree 2 + 1 ≤ 2 * 7 + 1 := by
    have h1x : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have hq_le : q.natDegree ≤ 10 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 10 h1x)).trans (by omega))
    omega
  exact quadratureVanishesResidual_of_natDegree (by omega) hq_deg fun μ₀ ↦ by
    simp [q, forwardPeakedPhase_def]

end DoubleGaussLegendreQuadrature

section Section4Benchmark

/-- Uniform $10$-cell spatial mesh on $[0, 1]$ with cell width $\Delta x_i = 1 / 10$. -/
def section4Mesh : SpatialMesh where
  nx := 10
  nx_pos := by omega
  edges i := (i : ℝ) / 10
  edges_zero := by simp
  strictMono_edges := fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)

/-- Cell count of `section4Mesh` equals $10$. -/
@[simp]
theorem section4Mesh_nx : section4Mesh.nx = 10 :=
  rfl

/-- Interface coordinate of `section4Mesh` at index `i`. -/
@[simp]
theorem section4Mesh_edges (i : Fin (section4Mesh.nx + 1)) :
    section4Mesh.edges i = (i : ℝ) / 10 :=
  rfl

/-- Every cell of `section4Mesh` has uniform width $1 / 10$. -/
theorem section4Mesh_cellWidth (i : Fin section4Mesh.nx) :
    cellWidth section4Mesh i = 1 / 10 := by
  rw [cellWidth_def, section4Mesh_edges, section4Mesh_edges]
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Total slab length of `section4Mesh` equals $1$. -/
theorem section4Mesh_domainLength : domainLength section4Mesh = 1 := by
  rw [domainLength_def, section4Mesh_edges]
  simp only [Fin.val_last, section4Mesh_nx]
  norm_num

/-- Non-vacuity witness for the continuous NSM system and `continuousNSM_iff_bte` on $[0, 1]$
with the degree-$10$ forward-peaked phase function `forwardPeakedPhase` ($f_{s,0} = 1$,
$f_{s,1} = 5/6$, $f_{s,2} = 15/26$, $f_s^* \ne 0$), $\sigma_t = 1$, $\sigma_s = 1 / 2$
($c = 0.5$), and strictly positive angular flux $\psi(x, \mu) = 2 + \frac{7}{12} x - \mu > 0$.
-/
theorem benchmark_section4_continuous_witness :
    let σt : ℝ → ℝ := fun _ ↦ 1
    let σs : ℝ → ℝ := fun _ ↦ 1 / 2
    let q : ℝ → ℝ := fun x ↦ 4 * π * (1 + (7 / 24) * x)
    let ψInPos : ℝ → ℝ := fun μ ↦ 2 - μ
    let ψInNeg : ℝ → ℝ := fun μ ↦ 31 / 12 - μ
    let ψ : ℝ → ℝ → ℝ := fun x μ ↦ 2 + (7 / 12) * x - μ
    let φ : ℝ → ℝ := scalarFlux ψ
    let J : ℝ → ℝ := angularCurrent ψ
    HoldsContinuousBTE σt σs forwardPeakedPhase q ψInPos ψInNeg 1 ψ ∧
      HoldsContinuousHighOrder σt σs forwardPeakedPhase q ψInPos ψInNeg 1 φ J ψ ∧
      HoldsContinuousLOSM σt σs forwardPeakedPhase q ψInPos ψInNeg 1 φ J ψ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, 0 < ψ x μ) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, scalarFlux ψ x ≠ 0) ∧
      (∃ prev curr : NSMIterState,
        HoldsNSMIterStep σt σs forwardPeakedPhase q ψInPos ψInNeg 1 prev curr ∧
          curr.ψ = ψ) := by
  intro σt σs q ψInPos ψInNeg ψ φ J
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hψ_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, 0 < ψ x μ := by
    intro x hx μ hμ
    dsimp only [ψ]
    linarith [hx.1, hμ.2]
  have hφ_eq : ∀ x : ℝ, scalarFlux ψ x = 4 * π * (2 + (7 / 12) * x) := by
    intro x
    rw [scalarFlux_def]
    simp_rw [show ∀ μ : ℝ, ψ x μ = (2 + (7 / 12) * x) - μ from fun _ ↦ rfl]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun _ : ℝ ↦ 2 + (7 / 12) * x).intervalIntegrable (-1) 1)
        ((by fun_prop : Continuous fun μ : ℝ ↦ μ).intervalIntegrable (-1) 1),
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul,
      integral_id_Icc]
    ring
  have hJ_eq : ∀ x : ℝ, angularCurrent ψ x = -(4 * π / 3) := by
    intro x
    rw [angularCurrent_def]
    have hexp : (fun μ : ℝ ↦ μ * ψ x μ) = fun μ : ℝ ↦ (2 + (7 / 12) * x) * μ - μ ^ 2 := by
      ext μ
      dsimp only [ψ]
      ring
    rw [hexp,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
      intervalIntegral.integral_const_mul, integral_id_Icc, integral_pow_Icc 2]
    norm_num
    ring
  have hE_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, eddingtonFactor ψ x = 1 / 3 := by
    intro x hx
    rw [eddingtonFactor_def]
    have hnum : ∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ x μ = (2 / 3 : ℝ) * (2 + (7 / 12) * x) := by
      have hexp : (fun μ : ℝ ↦ μ ^ 2 * ψ x μ) =
          fun μ : ℝ ↦ (2 + (7 / 12) * x) * μ ^ 2 - μ ^ 3 := by
        ext μ
        dsimp only [ψ]
        ring
      rw [hexp,
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        intervalIntegral.integral_const_mul, integral_pow_Icc 2, integral_pow_Icc 3]
      norm_num
      ring
    have hden : ∫ μ in (-1 : ℝ)..1, ψ x μ = 2 * (2 + (7 / 12) * x) := by
      have h := hφ_eq x
      rw [scalarFlux_def,
        show 4 * π * (2 + (7 / 12) * x) = 2 * π * (2 * (2 + (7 / 12) * x)) by ring] at h
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) h
    have hne : (2 + (7 / 12 : ℝ) * x) ≠ 0 := by linarith [hx.1]
    rw [hnum, hden, div_eq_iff (mul_ne_zero two_ne_zero hne)]
    ring
  have hres_eq :
      ∀ x : ℝ, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, residualFactor forwardPeakedPhase ψ x μ = 0 := by
    intro x μ hμ
    rw [residualFactor_def]
    have hcongr : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
        azimuthalAvg (phaseResidual forwardPeakedPhase) μ' μ * ψ x μ' =
          (2 + (7 / 12) * x) * azimuthalAvg (phaseResidual forwardPeakedPhase) μ μ' -
            μ' * azimuthalAvg (phaseResidual forwardPeakedPhase) μ μ' := fun μ' _ ↦ by
      rw [azimuthalAvg_comm]
      dsimp only [ψ]
      ring
    have haz_cont :
        Continuous (fun μ' : ℝ ↦ azimuthalAvg (phaseResidual forwardPeakedPhase) μ μ') := by
      rw [show (fun μ' : ℝ ↦ azimuthalAvg (phaseResidual forwardPeakedPhase) μ μ') =
          fun μ' : ℝ ↦ ∫ γ' in (0 : ℝ)..(2 * π),
            phaseResidual forwardPeakedPhase (scatteringCos μ' μ 0 γ') from
        funext fun μ' ↦ azimuthalAvg_eq_single_integral _ μ μ']
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
      have hsc : (fun p : ℝ × ℝ ↦ scatteringCos p.1 μ 0 p.2) =
          fun p : ℝ × ℝ ↦
            Real.cos (0 - p.2) * Real.sqrt ((1 - p.1 ^ 2) * (1 - μ ^ 2)) + p.1 * μ :=
        funext fun p ↦ scatteringCos_def p.1 μ 0 p.2
      exact (continuous_phaseResidual continuous_forwardPeakedPhase).comp (by rw [hsc]; fun_prop)
    have hmul_cont :
        Continuous (fun μ' : ℝ ↦ μ' * azimuthalAvg (phaseResidual forwardPeakedPhase) μ μ') :=
      continuous_id.mul haz_cont
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub
        ((haz_cont.const_mul _).intervalIntegrable (-1) 1)
        (hmul_cont.intervalIntegrable (-1) 1),
      intervalIntegral.integral_const_mul,
      integral_azimuthalAvg_phaseResidual_eq_zero continuous_forwardPeakedPhase hμ,
      integral_mul_azimuthalAvg_phaseResidual_eq_zero continuous_forwardPeakedPhase hμ]
    simp
  have hflux_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, scalarFlux ψ x ≠ 0 := by
    intro x hx
    rw [hφ_eq x]
    have hpos : (2 + (7 / 12 : ℝ) * x) ≠ 0 := by linarith [hx.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hpos
  have hbte : HoldsContinuousBTE σt σs forwardPeakedPhase q ψInPos ψInNeg 1 ψ := by
    refine ⟨fun x hx μ hμ ↦ ?_,
      fun μ _ ↦ by dsimp only [ψ, ψInPos]; ring,
      fun μ _ ↦ by dsimp only [ψ, ψInNeg]; ring⟩
    have hderiv : deriv (fun y ↦ ψ y μ) x = 7 / 12 := by
      rw [show (fun y ↦ ψ y μ) = fun y ↦ (7 / 12) * y + (2 - μ) from
        funext fun y ↦ by dsimp only [ψ]; ring]
      simp
    have hdir : directScatteringRHS σs forwardPeakedPhase ψ x μ =
        1 + (7 / 24) * x - (5 / 12) * μ := by
      rw [← prolongedScatteringRHS_eq_directScatteringRHS continuous_forwardPeakedPhase
          (by dsimp only [ψ]; fun_prop) hμ (hflux_ne x hx),
        prolongedScatteringRHS_def, phaseLegendreCoeff_forwardPeakedPhase_zero,
        phaseLegendreCoeff_forwardPeakedPhase_one, hE_eq x hx, hres_eq x μ hμ, hφ_eq x, hJ_eq x]
      dsimp only [σs]
      field_simp [hpi]
      ring
    rw [hderiv, hdir]
    dsimp only [σt, ψ, q]
    field_simp [hpi]
    ring
  have hφ_cd : ContDiff ℝ 1 φ := by
    rw [show φ = fun x ↦ 4 * π * (2 + (7 / 12) * x) from funext hφ_eq]
    fun_prop
  have hJ_cd : ContDiff ℝ 1 J := by
    rw [show J = fun _ ↦ -(4 * π / 3) from funext hJ_eq]
    exact contDiff_const
  have hψ_cont : Continuous ψ.uncurry := by dsimp only [ψ]; fun_prop
  have hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ) := fun μ _ ↦ by
    dsimp only [ψ]
    fun_prop
  have hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) = fun _ ↦ 7 / 12 from
      funext fun p ↦ by
        rw [show (fun y ↦ ψ y p.2) = fun y ↦ (7 / 12) * y + (2 - p.2) from
          funext fun y ↦ by dsimp only [ψ]; ring]
        simp]
    exact continuous_const
  have hnsm := (continuousNSM_iff_bte zero_lt_one continuous_const.continuousOn
    (fun _ _ ↦ zero_lt_one) continuous_forwardPeakedPhase hφ_cd hJ_cd hψ_cont hψ_diff
    hψ_deriv_cont hflux_ne).mpr ⟨hbte, fun x _ ↦ ⟨rfl, rfl⟩⟩
  rcases hnsm with ⟨hho, hlosm⟩
  have hho' :=
    (HoldsContinuousHighOrder_iff σt σs forwardPeakedPhase q ψInPos ψInNeg 1 φ J ψ).mp hho
  let prev := NSMIterState.init φ J ψ ψInPos ψInNeg
  let curr := NSMIterState.ofFlux 1 forwardPeakedPhase 1 φ J ψ (1 / 2)
  exact ⟨hbte, hho, hlosm, hψ_pos, hflux_ne, prev, curr,
    ⟨rfl, hho'.1, hho'.2.1, hho'.2.2, fun _ _ ↦ rfl, rfl, rfl, fun _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, hlosm⟩, rfl⟩

/-- Non-vacuity witness for the discrete LLD NSM system and `discreteNSM_iff_discreteBTE` on the
uniform $10$-cell mesh `section4Mesh` ($n_x = 10$), $16$-ordinate double-$S_8$ Gauss–Legendre
quadrature `doubleS8Quadrature` ($n_\mu = 16$), degree-$10$ forward-peaked phase function
`forwardPeakedPhase` ($f_s^* \ne 0$), $\sigma_t = 1$, $\sigma_s = 1 / 2$ ($c = 0.5$), and
strictly positive angular flux $\psi_{m,i,\alpha} = 2 + \frac{7}{12} x_{i,\alpha} - \mu_m > 0$.
-/
theorem benchmark_section4_doubleS8_witness :
    let fsBench : Fin section4Mesh.nx → ℝ → ℝ := fun _ ↦ forwardPeakedPhase
    let σtBench : Fin section4Mesh.nx → ℝ := fun _ ↦ 1
    let σsBench : Fin section4Mesh.nx → ℝ := fun _ ↦ 1 / 2
    let xNode (i : Fin section4Mesh.nx) (α : Fin 2) : ℝ :=
      section4Mesh.edges ⟨i.val + α.val,
        Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp α.isLt)⟩
    let qBench (i : Fin section4Mesh.nx) (α : Fin 2) : ℝ :=
      2 * π * (2 + (7 / 12) * xNode i α)
    let ψInPos : Fin doubleS8Quadrature.nmu → ℝ := fun m ↦ 2 - doubleS8Quadrature.mu m
    let ψInNeg : Fin doubleS8Quadrature.nmu → ℝ := fun m ↦ 31 / 12 - doubleS8Quadrature.mu m
    let ψBench (m : Fin doubleS8Quadrature.nmu) (i : Fin section4Mesh.nx) (α : Fin 2) : ℝ :=
      2 + (7 / 12) * xNode i α - doubleS8Quadrature.mu m
    let φBench : Fin section4Mesh.nx → Fin 2 → ℝ :=
      discreteCellScalarFlux doubleS8Quadrature ψBench
    let JBench : Fin section4Mesh.nx → Fin 2 → ℝ :=
      discreteCellCurrent doubleS8Quadrature ψBench
    HoldsDiscreteBTELLD doubleS8Quadrature section4Mesh σtBench σsBench fsBench
        qBench ψInPos ψInNeg ψBench ∧
      HoldsDiscreteHighOrderLLD doubleS8Quadrature section4Mesh σtBench σsBench fsBench
        qBench ψInPos ψInNeg φBench JBench ψBench ∧
      HoldsDiscreteLOSMLLD doubleS8Quadrature section4Mesh σtBench σsBench fsBench
        qBench ψInPos ψInNeg φBench JBench ψBench ∧
      QuadratureVanishesResidual doubleS8Quadrature fsBench ∧
      (∀ i α, discreteCellScalarFlux doubleS8Quadrature ψBench i α ≠ 0) ∧
      (∀ m i α, 0 < ψBench m i α) ∧
      ∃ prev curr : DiscreteNSMIterState doubleS8Quadrature section4Mesh,
        HoldsDiscreteNSMIterStep doubleS8Quadrature section4Mesh σtBench σsBench fsBench
            qBench ψInPos ψInNeg prev curr ∧
          curr.ψ = ψBench := by
  intro fsBench σtBench σsBench xNode qBench ψInPos ψInNeg ψBench φBench JBench
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hres : QuadratureVanishesResidual doubleS8Quadrature fsBench :=
    quadratureVanishesResidual_doubleS8_forwardPeaked
  have hx_nonneg : ∀ i α, 0 ≤ xNode i α := fun i α ↦ by
    dsimp only [xNode]
    rw [section4Mesh_edges]
    positivity
  have hψ_pos : ∀ m i α, 0 < ψBench m i α := fun m i α ↦ by
    dsimp only [ψBench]
    have hle := (doubleS8Quadrature.mu_mem_Icc m).2
    linarith [hx_nonneg i α]
  have hφ_eq : ∀ i α,
      discreteCellScalarFlux doubleS8Quadrature ψBench i α =
        4 * π * (2 + (7 / 12) * xNode i α) := by
    intro i α
    rw [discreteCellScalarFlux_apply]
    have hsum : (∑ m : Fin doubleS8Quadrature.nmu,
        doubleS8Quadrature.weight m * ψBench m i α) = 2 * (2 + (7 / 12) * xNode i α) := by
      rw [show (fun m : Fin doubleS8Quadrature.nmu ↦
          doubleS8Quadrature.weight m * ψBench m i α) =
        fun m ↦ (2 + (7 / 12) * xNode i α) * doubleS8Quadrature.weight m -
          doubleS8Quadrature.weight m * doubleS8Quadrature.mu m from funext fun m ↦ by
        dsimp only [ψBench]; ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        doubleS8Quadrature.sum_weight_eq, doubleS8Quadrature.sum_weight_mul_mu_eq]
      ring
    rw [hsum]
    ring
  have hJ_eq : ∀ i α,
      discreteCellCurrent doubleS8Quadrature ψBench i α = -(4 * π / 3) := by
    intro i α
    rw [discreteCellCurrent_apply]
    have hsum : (∑ m : Fin doubleS8Quadrature.nmu,
        doubleS8Quadrature.weight m * doubleS8Quadrature.mu m * ψBench m i α) = -(2 / 3 : ℝ) := by
      rw [show (fun m : Fin doubleS8Quadrature.nmu ↦
          doubleS8Quadrature.weight m * doubleS8Quadrature.mu m * ψBench m i α) =
        fun m ↦ (2 + (7 / 12) * xNode i α) *
          (doubleS8Quadrature.weight m * doubleS8Quadrature.mu m) -
          doubleS8Quadrature.weight m * doubleS8Quadrature.mu m ^ 2 from funext fun m ↦ by
        dsimp only [ψBench]; ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        doubleS8Quadrature.sum_weight_mul_mu_eq, doubleS8Quadrature.sum_weight_mul_mu_sq_eq]
      ring
    rw [hsum]
    ring
  have hE_eq : ∀ i α, discreteEddingtonFactor doubleS8Quadrature ψBench i α = 1 / 3 := by
    intro i α
    rw [discreteEddingtonFactor_apply]
    have hnum : (∑ m : Fin doubleS8Quadrature.nmu,
        doubleS8Quadrature.weight m * doubleS8Quadrature.mu m ^ 2 * ψBench m i α) =
        (2 / 3 : ℝ) * (2 + (7 / 12) * xNode i α) := by
      rw [show (fun m : Fin doubleS8Quadrature.nmu ↦
          doubleS8Quadrature.weight m * doubleS8Quadrature.mu m ^ 2 * ψBench m i α) =
        fun m ↦ (2 + (7 / 12) * xNode i α) *
          (doubleS8Quadrature.weight m * doubleS8Quadrature.mu m ^ 2) -
          doubleS8Quadrature.weight m * doubleS8Quadrature.mu m ^ 3 from funext fun m ↦ by
        dsimp only [ψBench]; ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        doubleS8Quadrature.sum_weight_mul_mu_sq_eq, doubleS8Quadrature.sum_weight_mul_mu_cube_eq]
      ring
    have hden : (∑ m : Fin doubleS8Quadrature.nmu,
        doubleS8Quadrature.weight m * ψBench m i α) = 2 * (2 + (7 / 12) * xNode i α) := by
      have h := hφ_eq i α
      rw [discreteCellScalarFlux_apply,
        show 4 * π * (2 + (7 / 12) * xNode i α) =
          2 * π * (2 * (2 + (7 / 12) * xNode i α)) by ring] at h
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) h
    have hne : (2 + (7 / 12 : ℝ) * xNode i α) ≠ 0 := by linarith [hx_nonneg i α]
    rw [hnum, hden, div_eq_iff (mul_ne_zero two_ne_zero hne)]
    ring
  have hF_eq : ∀ m i α,
      discreteResidualFactor doubleS8Quadrature fsBench ψBench m i α = 0 := by
    intro m i α
    rw [discreteResidualFactor_apply]
    have hm' := (QuadratureVanishesResidual_iff doubleS8Quadrature fsBench).mp hres i m
    have hnum : (∑ m' : Fin doubleS8Quadrature.nmu,
        doubleS8Quadrature.weight m' *
          azimuthalAvg (phaseResidual (fsBench i))
            (doubleS8Quadrature.mu m') (doubleS8Quadrature.mu m) *
          ψBench m' i α) = 0 := by
      rw [show (fun m' : Fin doubleS8Quadrature.nmu ↦
          doubleS8Quadrature.weight m' *
            azimuthalAvg (phaseResidual (fsBench i))
              (doubleS8Quadrature.mu m') (doubleS8Quadrature.mu m) *
            ψBench m' i α) =
        fun m' ↦ (2 + (7 / 12) * xNode i α) *
          (doubleS8Quadrature.weight m' *
            azimuthalAvg (phaseResidual (fsBench i))
              (doubleS8Quadrature.mu m) (doubleS8Quadrature.mu m')) -
          doubleS8Quadrature.weight m' * doubleS8Quadrature.mu m' *
            azimuthalAvg (phaseResidual (fsBench i))
              (doubleS8Quadrature.mu m) (doubleS8Quadrature.mu m') from funext fun m' ↦ by
        rw [azimuthalAvg_comm]; dsimp only [ψBench]; ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm'.1, hm'.2]
      ring
    rw [hnum, zero_div]
  have hflux_ne : ∀ i α, discreteCellScalarFlux doubleS8Quadrature ψBench i α ≠ 0 := by
    intro i α
    rw [hφ_eq i α]
    have hpos : (2 + (7 / 12 : ℝ) * xNode i α) ≠ 0 := by linarith [hx_nonneg i α]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hpos
  have hup : ∀ m i α,
      upwindCellTrace doubleS8Quadrature ψInPos ψInNeg ψBench m i α = ψBench m i α := by
    intro m i α
    rw [upwindCellTrace_def]
    rcases (by omega : α.val = 0 ∨ α.val = 1) with hα | hα
    · obtain rfl : α = 0 := Fin.ext hα
      simp only [↓reduceIte]
      split_ifs with hmu hi0
      · dsimp only [ψInPos, ψBench, xNode]
        have he0 : (⟨i.val + (0 : Fin 2).val,
            Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp (0 : Fin 2).isLt)⟩ :
            Fin (section4Mesh.nx + 1)) = 0 := Fin.ext (by simp [hi0])
        rw [he0, section4Mesh.edges_zero]
        ring
      · dsimp only [ψBench, xNode]
        have hi_lt : i.val < section4Mesh.nx := i.isLt
        have he_prev : (⟨(i.val - 1) + (1 : Fin 2).val,
            Nat.add_lt_add_of_lt_of_le (by omega : i.val - 1 < section4Mesh.nx)
              (Nat.lt_succ_iff.mp (1 : Fin 2).isLt)⟩ : Fin (section4Mesh.nx + 1)) =
            ⟨i.val + (0 : Fin 2).val,
              Nat.add_lt_add_of_lt_of_le hi_lt (Nat.lt_succ_iff.mp (0 : Fin 2).isLt)⟩ :=
          Fin.ext (by simp; omega)
        rw [he_prev]
      · rfl
    · obtain rfl : α = 1 := Fin.ext hα
      simp only [one_ne_zero, ↓reduceIte]
      split_ifs with hmu hlt
      · dsimp only [ψBench, xNode]
        have he_next : (⟨(i.val + 1) + (0 : Fin 2).val,
            Nat.add_lt_add_of_lt_of_le hlt (Nat.lt_succ_iff.mp (0 : Fin 2).isLt)⟩ :
            Fin (section4Mesh.nx + 1)) =
            ⟨i.val + (1 : Fin 2).val,
              Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp (1 : Fin 2).isLt)⟩ :=
          Fin.ext (by simp)
        rw [he_next]
      · dsimp only [ψInNeg, ψBench, xNode]
        have hnx : section4Mesh.nx = 10 := rfl
        have hi9 : i.val = 9 := by have := i.isLt; omega
        have he_last : (⟨i.val + (1 : Fin 2).val,
            Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp (1 : Fin 2).isLt)⟩ :
            Fin (section4Mesh.nx + 1)) = ⟨10, by omega⟩ :=
          Fin.ext (by simp [hi9])
        rw [he_last, section4Mesh_edges]
        norm_num
      · rfl
  have hbte : HoldsDiscreteBTELLD doubleS8Quadrature section4Mesh σtBench σsBench fsBench
      qBench ψInPos ψInNeg ψBench := by
    refine (HoldsDiscreteBTELLD_iff doubleS8Quadrature section4Mesh σtBench σsBench fsBench
      qBench ψInPos ψInNeg ψBench).mpr fun i m ↦ ?_
    have hup' : upwindCellTrace doubleS8Quadrature ψInPos ψInNeg ψBench m i = ψBench m i :=
      funext (hup m i)
    rw [hup', ← discreteProlongedRHS_eq_discreteBTERHS
      (fun _ ↦ continuous_forwardPeakedPhase) hflux_ne m i]
    have hdiff : ψBench m i 1 - ψBench m i 0 = (7 / 12 : ℝ) * cellWidth section4Mesh i := by
      dsimp only [ψBench, xNode]
      have he1 : (⟨i.val + (1 : Fin 2).val,
          Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp (1 : Fin 2).isLt)⟩ :
          Fin (section4Mesh.nx + 1)) = i.succ := Fin.ext rfl
      have he0 : (⟨i.val + (0 : Fin 2).val,
          Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp (0 : Fin 2).isLt)⟩ :
          Fin (section4Mesh.nx + 1)) = i.castSucc := Fin.ext rfl
      rw [cellWidth_def, he1, he0]
      ring
    ext α
    rcases (by omega : α.val = 0 ∨ α.val = 1) with hα | hα
    · obtain rfl : α = 0 := Fin.ext hα
      rw [discreteProlongedRHS_def]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        lldBoundaryMatrix_mulVec_zero, lldInteriorMatrix_mulVec_zero,
        lldMassMatrix_mulVec_zero, hadamardVec_apply, hE_eq, hφ_eq, hJ_eq]
      rw [hF_eq m i 0]
      dsimp only [fsBench, σtBench, σsBench, qBench]
      rw [phaseLegendreCoeff_forwardPeakedPhase_zero, phaseLegendreCoeff_forwardPeakedPhase_one]
      have h01 : -(ψBench m i 0) + (1 / 2 : ℝ) * (ψBench m i 0 + ψBench m i 1) =
          (1 / 2 : ℝ) * (ψBench m i 1 - ψBench m i 0) := by ring
      rw [h01, hdiff]
      dsimp only [ψBench]
      field_simp [hpi]
      ring
    · obtain rfl : α = 1 := Fin.ext hα
      rw [discreteProlongedRHS_def]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        lldBoundaryMatrix_mulVec_one, lldInteriorMatrix_mulVec_one,
        lldMassMatrix_mulVec_one, hadamardVec_apply, hE_eq, hφ_eq, hJ_eq]
      rw [hF_eq m i 1]
      dsimp only [fsBench, σtBench, σsBench, qBench]
      rw [phaseLegendreCoeff_forwardPeakedPhase_zero, phaseLegendreCoeff_forwardPeakedPhase_one]
      have h10 : ψBench m i 1 + -(1 / 2 : ℝ) * (ψBench m i 0 + ψBench m i 1) =
          (1 / 2 : ℝ) * (ψBench m i 1 - ψBench m i 0) := by ring
      rw [h10, hdiff]
      dsimp only [ψBench]
      field_simp [hpi]
      ring
  have hnsm := (discreteNSM_iff_discreteBTE (fun _ ↦ zero_lt_one)
    (fun _ ↦ continuous_forwardPeakedPhase) hres hflux_ne).mpr ⟨hbte, rfl, rfl⟩
  let prev := DiscreteNSMIterState.ofFlux doubleS8Quadrature section4Mesh 0
    fsBench φBench JBench ψBench (1 / 2)
  let curr := DiscreteNSMIterState.ofFlux doubleS8Quadrature section4Mesh 1
    fsBench φBench JBench ψBench (1 / 2)
  refine ⟨hbte, hnsm.1, hnsm.2, hres, hflux_ne, hψ_pos, prev, curr, ?_, rfl⟩
  exact (HoldsDiscreteNSMIterStep_iff doubleS8Quadrature section4Mesh σtBench σsBench fsBench
    qBench ψInPos ψInNeg prev curr).mpr
    ⟨rfl, (HoldsDiscreteHighOrderLLD_iff doubleS8Quadrature section4Mesh σtBench σsBench fsBench
      qBench ψInPos ψInNeg φBench JBench ψBench).mp hnsm.1,
      rfl, rfl, rfl, rfl, rfl, hnsm.2⟩

end Section4Benchmark

end Papers.arxiv_2607_03967

