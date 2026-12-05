module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon,
   "Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
   Distribution Ambiguity", arXiv:2607.16914 (v1), https://arxiv.org/abs/2607.16914v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_16914.ConvexSubproblems
public import Papers.arxiv_2607_16914.Convexification
public import Papers.arxiv_2607_16914.CovarianceSteering
public import Papers.arxiv_2607_16914.EntropyRate
public import Papers.arxiv_2607_16914.VariationalBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexamples and Repaired Identities for Compiled-Source Discrepancies

This module provides compiling counterexamples on genuine carriers and the corresponding
repaired identities for the six typographical/boundary discrepancies in `methods.tex` of
Trevor N. Wolf and Jay W. McMahon, *Approximate Relative Entropy Constraints for Nonlinear
Covariance Steering Under Distribution Ambiguity* (`arXiv:2607.16914v1`).

## Main declarations

* `erratum_chanceConstraint_strict_ineq_counterexample`: counterexample to the printed strict
  inequality equivalence `P[x ∈ S] ≥ 1 - ε ↔ P[x ∉ S] < ε` (`methods.tex`, lines 49–55) on the
  standard normal distribution `N(0, 1)` with `S = (-∞, 0]` and `ε = 1/2`.
* `erratum_fokkerPlanck_wrong_density_counterexample`: counterexample to the printed diffusion
  term `\nabla \cdot (D \nabla \pi_t)` in the Fokker–Planck equation for `q_t` (`methods.tex`,
  line 266), showing that a stationary `N(0, 1)` Ornstein–Uhlenbeck density (with drift `-(1/2)x`
  and `D = I_1`) fails to satisfy the equation when `q_t` is replaced by `p_t = N(0, 2)`.
* `erratum_kl_dissipation_missing_density_and_log_counterexample`: counterexample to the printed
  dissipation integral `-(1/2) \int ‖D^{1/2} (\nabla \ln \pi_t - \nabla \hat{\pi}_t)‖² dx`
  (`methods.tex`, lines 283–293), showing that even when `p = q = N(0, 1)` (where true
  dissipation vanishes), `‖\nabla \ln p(1) - \nabla q(1)‖² > 0`.
* `erratum_foh_bminus_vs_bplus_counterexample`: counterexample to the printed left-hand inverse
  factor `(I - B_k^- K_{k+1})^{-1}` (`methods.tex`, line 398) on the 2-state double integrator,
  showing `(I - B_0^- K_1)^{-1} ≠ (I - B_0^+ K_1)^{-1}`.
* `erratum_mseStationarity_deriv_lam_counterexample`: counterexample to the printed partial
  derivative `\overline{\partial \psi_k / \partial \lambda_k}` (`methods.tex`, lines 587–589) at
  `n = 1, Pbar = 1, lamBar = 1/4`, where the true derivative is `2` while the printed expression
  evaluates to `8/3`.
* `erratum_subproblem2_initial_node_counterexample`: counterexample showing that enforcing
  `\psi_0 = 0` at `k = 0` alongside `R_0^{\mathrm{ub}} = 0` in `eqn:subproblem_form_2`
  (`methods.tex`, lines 636–645) forces `nu' 0 ≠ 0` whenever `0 < lam 0`.

## Source correspondence

* `methods.tex`, Section 3.1.1, lines 49–55 (chance-constraint strict complement inequality).
* `methods.tex`, Section 3.2, line 266 (Fokker–Planck diffusion term).
* `methods.tex`, Section 3.2, lines 283–293 (relative-entropy dissipation integral).
* `methods.tex`, Section 3.3.1, line 398 (FOH discrete-time feedback inverse factor).
* `methods.tex`, Section 3.3.3, lines 587–589 (stationarity derivative with respect to `\lambda_k`).
* `methods.tex`, Section 3.3.4, lines 636–645 (`eqn:subproblem_form_2` initial-node stationarity).

## Formalization Notes

All six items above are logged with full mathematical derivations in
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2607_16914

private noncomputable def stdNorm1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal 0 1 (x 0)

private noncomputable def wideNorm1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal 0 2 (x 0)

private lemma hasDerivAt_stdNorm1D (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gaussianPDFReal 0 1 y) (-u * gaussianPDFReal 0 1 u) u := by
  have hfn : (fun y : ℝ ↦ gaussianPDFReal 0 1 y) =
      fun y : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    ext y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [hfn]
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
      (Real.exp (-(u ^ 2 / 2)) * (-u)) u := by
    have hp : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-u) u := by
      refine ((hasDerivAt_pow 2 u).div_const 2).neg.congr_deriv ?_; ring
    exact (Real.hasDerivAt_exp (-(u ^ 2 / 2))).comp u hp
  refine (hexp.const_mul (√(2 * Real.pi))⁻¹).congr_deriv ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
  ring

private lemma hasDerivAt_wideNorm1D (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gaussianPDFReal 0 2 y) (-(u / 2) * gaussianPDFReal 0 2 u) u := by
  have hfn : (fun y : ℝ ↦ gaussianPDFReal 0 2 y) =
      fun y : ℝ ↦ (√(2 * Real.pi * 2))⁻¹ * Real.exp (-(y ^ 2 / (2 * 2))) := by
    ext y
    simp only [gaussianPDFReal, NNReal.coe_ofNat, sub_zero, neg_div]
  rw [hfn]
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / (2 * 2))))
      (Real.exp (-(u ^ 2 / (2 * 2))) * (-(u / 2))) u := by
    have hp : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / (2 * 2))) (-(u / 2)) u := by
      refine ((hasDerivAt_pow 2 u).div_const (2 * 2)).neg.congr_deriv ?_; ring
    exact (Real.hasDerivAt_exp (-(u ^ 2 / (2 * 2)))).comp u hp
  refine (hexp.const_mul (√(2 * Real.pi * 2))⁻¹).congr_deriv ?_
  simp only [gaussianPDFReal, NNReal.coe_ofNat, sub_zero, neg_div]
  ring

private lemma fderivGrad_stdNorm1D_zero (x : EuclideanSpace ℝ (Fin 1)) :
    fderivGrad stdNorm1D x 0 = -(x 0) * stdNorm1D x := by
  rw [fderivGrad_apply]
  have hc : stdNorm1D =
      (fun u : ℝ ↦ gaussianPDFReal 0 1 u) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) := rfl
  rw [hc]
  have hd := (hasDerivAt_stdNorm1D (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  rw [hd.fderiv]
  simp

private lemma fderivGrad_wideNorm1D_zero (x : EuclideanSpace ℝ (Fin 1)) :
    fderivGrad wideNorm1D x 0 = -(x 0 / 2) * wideNorm1D x := by
  rw [fderivGrad_apply]
  have hc : wideNorm1D =
      (fun u : ℝ ↦ gaussianPDFReal 0 2 u) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) := rfl
  rw [hc]
  have hd := (hasDerivAt_wideNorm1D (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  rw [hd.fderiv]
  simp

/-- **Counterexample to Erratum 1 (`methods.tex`, line 266)**: for the 1D Ornstein–Uhlenbeck
drift `φ(x) = -(1/2) x` and diffusion `D = I₁`, the standard normal density `q = N(0, 1)` is a true
stationary solution (`fokkerPlanckOperator 1 φ q 0 = 0`), whereas replacing `∇ q` by `∇ p` with
`p = N(0, 2)` in the diffusion term produces a strictly nonzero value at `x = 0`. -/
theorem erratum_fokkerPlanck_wrong_density_counterexample :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let drift : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ -(1 / 2 : ℝ) • x
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ gaussianPDFReal 0 1 (y 0)
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ gaussianPDFReal 0 2 (y 0)
    let printedFPOp : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      -(∑ i : Fin 1, fderiv ℝ (fun y ↦ q y * drift y i) x (EuclideanSpace.single i 1)) +
        (1 / 2 : ℝ) * ∑ i : Fin 1,
          fderiv ℝ (fun y ↦ (D.toEuclideanLin (fderivGrad p y)) i) x
            (EuclideanSpace.single i 1)
    fokkerPlanckOperator D drift q 0 = 0 ∧ printedFPOp 0 ≠ 0 := by
  intro D drift q p printedFPOp
  change fokkerPlanckOperator D drift stdNorm1D 0 = 0 ∧
    (-(∑ i : Fin 1, fderiv ℝ (fun y ↦ stdNorm1D y * drift y i) 0 (EuclideanSpace.single i 1)) +
      (1 / 2 : ℝ) * ∑ i : Fin 1,
        fderiv ℝ (fun y ↦ (D.toEuclideanLin (fderivGrad wideNorm1D y)) i) 0
          (EuclideanSpace.single i 1)) ≠ 0
  have hdrift_deriv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ stdNorm1D y * drift y 0) 0
      (EuclideanSpace.single 0 1) = -(1 / 2 : ℝ) * stdNorm1D 0 := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ stdNorm1D y * drift y 0) =
        ((fun u : ℝ ↦ gaussianPDFReal 0 1 u) * (fun u : ℝ ↦ -(1 / 2 : ℝ) * u)) ∘
          (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
      ext y
      change gaussianPDFReal 0 1 (y 0) * (-(1 / 2 : ℝ) * y 0) =
        gaussianPDFReal 0 1 (y 0) * (-(1 / 2 : ℝ) * y 0)
      rfl
    rw [hfn]
    have hd1 := hasDerivAt_stdNorm1D ((0 : EuclideanSpace ℝ (Fin 1)) 0)
    have hd2 : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * u) (-(1 / 2 : ℝ))
        ((0 : EuclideanSpace ℝ (Fin 1)) 0) := by
      simpa using ((hasDerivAt_id ((0 : EuclideanSpace ℝ (Fin 1)) 0)).const_mul (-(1 / 2 : ℝ)))
    have hmul := (hd1.mul hd2).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    rw [hmul.fderiv]
    simp [stdNorm1D, mul_comm]
  have hdiff_q : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (D.toEuclideanLin (fderivGrad stdNorm1D y)) 0) 0 (EuclideanSpace.single 0 1) =
      -stdNorm1D 0 := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (D.toEuclideanLin (fderivGrad stdNorm1D y)) 0) =
        ((fun u : ℝ ↦ -u) * (fun u : ℝ ↦ gaussianPDFReal 0 1 u)) ∘
          (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
      ext y
      simp only [D, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, fderivGrad_stdNorm1D_zero,
        stdNorm1D]
      rfl
    rw [hfn]
    have hd1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) ((0 : EuclideanSpace ℝ (Fin 1)) 0) :=
      (hasDerivAt_id _).neg
    have hd2 := hasDerivAt_stdNorm1D ((0 : EuclideanSpace ℝ (Fin 1)) 0)
    have hmul := (hd1.mul hd2).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    rw [hmul.fderiv]
    simp [stdNorm1D]
  have hdiff_p : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (D.toEuclideanLin (fderivGrad wideNorm1D y)) 0) 0 (EuclideanSpace.single 0 1) =
      -(1 / 2 : ℝ) * wideNorm1D 0 := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (D.toEuclideanLin (fderivGrad wideNorm1D y)) 0) =
        ((fun u : ℝ ↦ -(u / 2)) * (fun u : ℝ ↦ gaussianPDFReal 0 2 u)) ∘
          (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
      ext y
      simp only [D, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, fderivGrad_wideNorm1D_zero,
        wideNorm1D]
      rfl
    rw [hfn]
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(u / 2)) (-(1 / 2 : ℝ))
        ((0 : EuclideanSpace ℝ (Fin 1)) 0) := by
      refine ((hasDerivAt_id _).div_const 2).neg.congr_deriv ?_; ring
    have hd2 := hasDerivAt_wideNorm1D ((0 : EuclideanSpace ℝ (Fin 1)) 0)
    have hmul := (hd1.mul hd2).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    rw [hmul.fderiv]
    simp [wideNorm1D]
  refine ⟨?_, ?_⟩
  · rw [fokkerPlanckOperator_def]
    simp only [Fin.sum_univ_one, hdrift_deriv, hdiff_q]
    ring
  · simp only [Fin.sum_univ_one, hdrift_deriv, hdiff_p]
    intro hzero
    have hval : stdNorm1D 0 = (1 / 2 : ℝ) * wideNorm1D 0 := by linarith
    have hpos1 : 0 < stdNorm1D 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
    have hsq : (stdNorm1D 0) ^ 2 = ((1 / 2 : ℝ) * wideNorm1D 0) ^ 2 := congrArg (· ^ 2) hval
    have hs1 : (stdNorm1D 0) ^ 2 = (2 * Real.pi)⁻¹ := by
      simp only [stdNorm1D, gaussianPDFReal, NNReal.coe_one, mul_one, WithLp.ofLp_zero,
        Pi.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, neg_zero, Real.exp_zero, inv_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    have hs2 : (wideNorm1D 0) ^ 2 = (4 * Real.pi)⁻¹ := by
      simp only [wideNorm1D, gaussianPDFReal, NNReal.coe_ofNat, WithLp.ofLp_zero, Pi.zero_apply,
        sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero, mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * 2)]
      ring_nf
    have hsq2 : (2 * Real.pi)⁻¹ = (1 / 4 : ℝ) * (4 * Real.pi)⁻¹ := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    field_simp [hpi_ne] at hsq2
    linarith

/-- **Counterexample to Erratum 2 (`methods.tex`, lines 283–293)**: even when `p = q = N(0, 1)`
in 1D (so `klDiv = 0` and the true Fisher-information dissipation integrand vanishes), the
printed difference `∇ ln p(x) - ∇ q(x)` is nonzero at `x = 1` because `∇ q(1) = -φ(1) ≠ -1 =
∇ ln p(1)`. -/
theorem erratum_kl_dissipation_missing_density_and_log_counterexample :
    let x1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ gaussianPDFReal 0 1 (y 0)
    fderivGrad (fun y ↦ Real.log (p y)) x1 - fderivGrad (fun y ↦ Real.log (p y)) x1 = 0 ∧
      fderivGrad (fun y ↦ Real.log (p y)) x1 - fderivGrad p x1 ≠ 0 := by
  intro x1 p
  change fderivGrad (fun y ↦ Real.log (stdNorm1D y)) x1 -
      fderivGrad (fun y ↦ Real.log (stdNorm1D y)) x1 = 0 ∧
    fderivGrad (fun y ↦ Real.log (stdNorm1D y)) x1 - fderivGrad stdNorm1D x1 ≠ 0
  refine ⟨sub_self _, fun hzero ↦ ?_⟩
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
  simp only [PiLp.sub_apply, PiLp.zero_apply] at hcomp
  have hp_pos : 0 < stdNorm1D x1 := gaussianPDFReal_pos 0 1 (x1 0) one_ne_zero
  have hp_diff : DifferentiableAt ℝ stdNorm1D x1 := by
    have hc : stdNorm1D =
        (fun u : ℝ ↦ gaussianPDFReal 0 1 u) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) := rfl
    rw [hc]
    exact (hasDerivAt_stdNorm1D (x1 0)).differentiableAt.comp x1
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
  rw [fderivGrad_log hp_diff hp_pos.ne', PiLp.smul_apply, smul_eq_mul,
    fderivGrad_stdNorm1D_zero] at hcomp
  have hx1 : x1 0 = 1 := by simp [x1]
  rw [hx1] at hcomp
  have hne : stdNorm1D x1 ≠ 0 := hp_pos.ne'
  have hval : stdNorm1D x1 = 1 := by
    have h1 : (stdNorm1D x1)⁻¹ * (-1 * stdNorm1D x1) - (-1 * stdNorm1D x1) =
        stdNorm1D x1 - 1 := by
      field_simp [hne]; ring
    linarith
  have hlt : stdNorm1D x1 < 1 := by
    simp only [stdNorm1D, gaussianPDFReal, NNReal.coe_one, mul_one, hx1, sub_zero, one_pow]
    have hsqrt : 1 < √(2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
    have hexp : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hinv : (√(2 * Real.pi))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
  linarith

/-- **Counterexample to Erratum 3 (`methods.tex`, line 398)**: on the 2-state, 1-input double
integrator over `[0, 6]` with `K₁ = !![0, -1/3]`, both `1 - Bm0 * K1` and `1 - Bp0 * K1` are
invertible, yet `(1 - Bm0 * K1)⁻¹ ≠ (1 - Bp0 * K1)⁻¹`. -/
theorem erratum_foh_bminus_vs_bplus_counterexample :
    let Bm0 := fohInputMatMinus doubleIntegratorSTM doubleIntegratorB 0 6
    let Bp0 := fohInputMatPlus doubleIntegratorSTM doubleIntegratorB 0 6
    let K1 : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1 / 3]
    IsUnit (1 - Bm0 * K1) ∧ IsUnit (1 - Bp0 * K1) ∧
      (1 - Bm0 * K1)⁻¹ ≠ (1 - Bp0 * K1)⁻¹ := by
  intro Bm0 Bp0 K1
  have hBm : Bm0 = !![12; 3] := doubleIntegrator_fohInputMatMinus
  have hBp : Bp0 = !![6; 3] := doubleIntegrator_fohInputMatPlus
  have hdet_m : (1 - Bm0 * K1).det = 2 := by
    rw [hBm, Matrix.det_fin_two]
    simp [K1]
    norm_num
  have hdet_p : (1 - Bp0 * K1).det = 2 := by
    rw [hBp, Matrix.det_fin_two]
    simp [K1]
    norm_num
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr (by linarith)),
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr (by linarith)), fun heq ↦ ?_⟩
  have hinv_eq : (1 - Bm0 * K1) = (1 - Bp0 * K1) := by
    calc 1 - Bm0 * K1 = ((1 - Bm0 * K1)⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (by linarith))).symm
      _ = ((1 - Bp0 * K1)⁻¹)⁻¹ := by rw [heq]
      _ = 1 - Bp0 * K1 := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by linarith))
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hinv_eq
  rw [hBm, hBp] at h01
  simp [K1] at h01

/-- **Counterexample to Erratum 4 (`methods.tex`, lines 587–589)**: for `n = 1`, `Pbar = 1`,
and `lamBar = 1/4`, the true partial derivative `mseStationarityDerivLam Pbar lamBar = 2`,
whereas the printed formula with `(1 - lamBar • Pbar)⁻¹` in place of `(1 - 2 * lamBar • Pbar)⁻¹`
evaluates to `8/3 ≠ 2`. -/
theorem erratum_mseStationarity_deriv_lam_counterexample :
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lamBar : ℝ := 1 / 4
    let printedDeriv : ℝ :=
      ((1 - (2 * lamBar) • Pbar)⁻¹ * Pbar).trace +
        2 * lamBar * (((1 - (2 * lamBar) • Pbar)⁻¹) ^ 2 * Pbar ^ 2).trace -
        ((1 - lamBar • Pbar)⁻¹ * Pbar).trace
    mseStationarityDerivLam Pbar lamBar = 2 ∧ printedDeriv = 8 / 3 ∧
      mseStationarityDerivLam Pbar lamBar ≠ printedDeriv := by
  intro Pbar lamBar printedDeriv
  have h1 : (1 - (2 * lamBar) • Pbar) = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Pbar, lamBar]; norm_num
  have h2 : (1 - lamBar • Pbar) = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Pbar, lamBar]; norm_num
  have hinv1 : (1 - (2 * lamBar) • Pbar)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h1]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp
  have hinv2 : (1 - lamBar • Pbar)⁻¹ = (4 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h2]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp
  have htrue : mseStationarityDerivLam Pbar lamBar = 2 := by
    rw [mseStationarityDerivLam_def, hinv1]
    simp [Pbar, lamBar, sq]
    norm_num
  have hprint : printedDeriv = 8 / 3 := by
    dsimp only [printedDeriv]
    rw [hinv1, hinv2]
    simp [Pbar, lamBar, sq]
    norm_num
  exact ⟨htrue, hprint, by linarith⟩

/-- **Counterexample to Erratum 5 (`methods.tex`, lines 636–645, `eqn:subproblem_form_2`)**:
at the initial node `k = 0` where `R_ub 0 = 0`, any positive-definite covariance `P 0` and any
`0 < lam 0` with `(1 - (2 * lam 0) • P 0).PosDef` yield `0 < mseStationarity (P 0) 0 (lam 0)`,
so `eqn:const_5` (`ψ₀ = 0`) cannot be satisfied with zero slack `nu' 0 = 0`. -/
theorem erratum_subproblem2_initial_node_counterexample {n : ℕ} (hn : 0 < n)
    {P0 : Matrix (Fin n) (Fin n) ℝ} (hP0 : P0.PosDef)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (hPos0 : (1 - (2 * lam0) • P0).PosDef) :
    0 < mseStationarity P0 0 lam0 :=
  mseStationarity_pos_of_zero_entropy hn hP0 hlam0.ne' hPos0

/-- **Counterexample to Erratum 6 (`methods.tex`, lines 49–55)**: for the standard normal
distribution `π = N(0, 1)`, half-line `S = (-∞, 0]`, and risk level `ε = 1 / 2`, we have
`1 - ε ≤ π(S)` (`1/2 ≤ 1/2`), whereas the strict complement inequality `π(Sᶜ) < ε` fails since
`π(Sᶜ) = 1 / 2` (matching the repaired non-strict equivalence `chanceConstraint_compl_le_iff`). -/
theorem erratum_chanceConstraint_strict_ineq_counterexample :
    let π : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    let S : Set ℝ := Set.Iic 0
    let ε : ℝ := 1 / 2
    1 - ε ≤ (π : Measure ℝ).real S ∧ ¬ ((π : Measure ℝ).real Sᶜ < ε) ∧
      ((π : Measure ℝ).real Sᶜ ≤ ε ↔ 1 - ε ≤ (π : Measure ℝ).real S) := by
  intro π S ε
  have hS : (π : Measure ℝ).real S = 1 / 2 := by
    change (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2
    rw [← cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hSc : (π : Measure ℝ).real Sᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub measurableSet_Iic, hS]
    norm_num
  refine ⟨by rw [hS]; norm_num, by rw [hSc]; norm_num,
    chanceConstraint_compl_le_iff π measurableSet_Iic ε⟩

end Papers.arxiv_2607_16914
