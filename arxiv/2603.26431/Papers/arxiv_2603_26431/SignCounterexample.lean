module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_26431.DiracQuadratureControl

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Controlled-ODE / Gaussian / Gauss–Hermite Sign-Reversal Witness

This module proves the closed-form differential entropy formula for nondegenerate multivariate
Gaussian densities on `EuclideanSpace ℝ ι_y` and constructs a self-contained controlled-ODE,
standard-Gaussian noise, and exact two-point Gauss–Hermite quadrature witness demonstrating the
minimization sign discrepancy in `eq:optimisation_prbl_inst` and `eq:optimisation_prbl_tilt`
(`sections/in_practice.tex`) of `arXiv:2603.26431v3`, under standard Lean axioms.

## Main declarations

* `densityDiffEntropy_multivariateGaussianPDFReal`: closed-form differential entropy
  $H(\mathcal{N}(m, R)) = \tfrac{1}{2}\bigl(|\iota_y|(1 + \log(2\pi)) + \log\det R\bigr)$.
* `signCounterexampleVec`, `signCounterexampleNoisePDF`, `signCounterexampleNoiseEntropy`,
  `signCounterexamplePriorWeight`, `signCounterexampleParticle`, `signCounterexampleTraj`,
  `signCounterexampleSensitivity`, `signCounterexampleQuadWeight`,
  `signCounterexampleQuadNode`, `signCounterexamplePolicyZero`, `signCounterexamplePolicyOne`:
  genuine controlled-ODE, standard normal noise, and exact two-point Gauss–Hermite quadrature data
  on horizon $T = 1$ with budget $K = 1$.
* `signCounterexample_inst_and_tilt_minimization_reversal`: proves that under all standing
  dynamical, sensitivity, Fisher-information, replicator, and budget assumptions, the literal
  $\min_{u, w}$ objective in `eq:optimisation_prbl_inst` and `eq:optimisation_prbl_tilt` is
  nonnegative on all measurable policies, attains its global minimum $0$ at the inactive policy
  $w \equiv 0$, and takes a strictly positive value at $w \equiv 1$, whereas the repaired
  minimization objectives `instDiracQuadMinObjective` and `tiltDiracQuadMinObjective` attain
  their strictly negative global minimum at $w \equiv 1$.

## Source correspondence

* `sections/in_practice.tex`: Section 5.3 (`eq:optimisation_prbl_inst`) and Section 5.4
  (`eq:optimisation_prbl_tilt`); see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_26431

section SignCounterexample

/-- Closed-form differential entropy of a nondegenerate multivariate Gaussian Lebesgue density on
`EuclideanSpace ℝ ι_y`:
$H(\mathcal{N}(m, R)) = \tfrac{1}{2}\bigl(|\iota_y|(1 + \log(2\pi)) + \log\det R\bigr)$. -/
theorem densityDiffEntropy_multivariateGaussianPDFReal {ι_y : Type*} [Fintype ι_y] [DecidableEq ι_y]
    (m : EuclideanSpace ℝ ι_y) {R : Matrix ι_y ι_y ℝ} (hR : R.PosDef) :
    densityDiffEntropy (volume : Measure (EuclideanSpace ℝ ι_y))
      (TauCeti.Probability.multivariateGaussianPDFReal m R) =
      2⁻¹ * ((Fintype.card ι_y : ℝ) * (1 + Real.log (2 * Real.pi)) + Real.log R.det) := by
  let p := TauCeti.Probability.multivariateGaussianPDFReal m R
  have hint_eq : ∫ y, p y * Real.log (p y) ∂(volume : Measure (EuclideanSpace ℝ ι_y)) =
      ∫ y, Real.log (p y) ∂(multivariateGaussian m R) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hR m,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF m R)
        (ae_of_all _ fun _ ↦ by
          rw [TauCeti.Probability.multivariateGaussianPDF_def]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m R y),
      smul_eq_mul]
  have hlog (y : EuclideanSpace ℝ ι_y) :
      Real.log (p y) =
        (-(Fintype.card ι_y : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log R.det) -
          2⁻¹ * ⟪y - m, R⁻¹.toEuclideanLin (y - m)⟫ := by
    dsimp only [p]; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet : 0 < R.det := hR.det_pos
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]; ring
  have hq_int : Integrable (fun y : EuclideanSpace ℝ ι_y ↦ ⟪y - m, R⁻¹.toEuclideanLin (y - m)⟫)
      (multivariateGaussian m R) :=
    InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id R⁻¹ m
  have hq_eval : ∫ y : EuclideanSpace ℝ ι_y, ⟪y - m, R⁻¹.toEuclideanLin (y - m)⟫
      ∂(multivariateGaussian m R) = (Fintype.card ι_y : ℝ) := by
    rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hR.inv.isHermitian, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian m hR.posSemidef,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'),
      Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
  rw [densityDiffEntropy_def, hint_eq]; simp_rw [hlog]
  rw [integral_sub (integrable_const _) (hq_int.const_mul 2⁻¹), integral_const, probReal_univ,
    one_smul, integral_const_mul, hq_eval]; ring

/-- Embedding `r ↦ (r)` into `EuclideanSpace ℝ (Fin 1)` for the one-dimensional controlled-ODE
counterexample. -/
def signCounterexampleVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]

/-- Standard univariate Gaussian density $\mathcal{N}(0, 1)$ on `EuclideanSpace ℝ (Fin 1)`. -/
def signCounterexampleNoisePDF : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Exact differential entropy $H(\varepsilon_0) = \tfrac{1}{2}(1 + \log(2\pi))$ of
`signCounterexampleNoisePDF`. -/
def signCounterexampleNoiseEntropy : Fin 1 → ℝ :=
  fun j ↦ densityDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (signCounterexampleNoisePDF j)

/-- Symmetric two-particle prior weights $m = (\tfrac{1}{2}, \tfrac{1}{2})$. -/
def signCounterexamplePriorWeight : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Symmetric prior parameter particles $\theta_0 = -1$, $\theta_1 = +1$ in
`EuclideanSpace ℝ (Fin 1)`. -/
def signCounterexampleParticle : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![signCounterexampleVec (-1), signCounterexampleVec 1]

/-- Controlled ODE particle trajectories $x_k(t) = t \cdot \theta_k$ solving $\dot{x}_k = \theta_k$,
$x_k(0) = 0$. -/
def signCounterexampleTraj (k : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  t • signCounterexampleParticle k

/-- Parameter sensitivity trajectory $G(t) = t \cdot I_1$ solving $\dot{G} = I_1$, $G(0) = 0$. -/
def signCounterexampleSensitivity (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := t • 1

/-- Exact two-point Gauss–Hermite quadrature weights $(\tfrac{1}{2}, \tfrac{1}{2})$ for
$\mathcal{N}(0, 1)$. -/
def signCounterexampleQuadWeight : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Exact two-point Gauss–Hermite quadrature nodes $\xi_0 = -1$, $\xi_1 = +1$ for
$\mathcal{N}(0, 1)$. -/
def signCounterexampleQuadNode : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  ![fun _ ↦ signCounterexampleVec (-1), fun _ ↦ signCounterexampleVec 1]

/-- Identically inactive sampling policy $w \equiv 0$. -/
def signCounterexamplePolicyZero : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0

/-- Identically active sampling policy $w \equiv 1$. -/
def signCounterexamplePolicyOne : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1

private lemma signCounterexampleNoisePDF_vec (r : ℝ) :
    signCounterexampleNoisePDF 0 (signCounterexampleVec r) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-r ^ 2 / 2) := by
  simp only [signCounterexampleNoisePDF, TauCeti.Probability.multivariateGaussianPDFReal_def,
    Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one, sub_zero, inv_one,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
    signCounterexampleVec, Matrix.cons_val_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.one_mulVec]
  ring_nf

private lemma signCounterexampleNoiseEntropy_eq :
    signCounterexampleNoiseEntropy 0 = (1 + Real.log (2 * Real.pi)) / 2 := by
  rw [signCounterexampleNoiseEntropy, signCounterexampleNoisePDF,
    densityDiffEntropy_multivariateGaussianPDFReal 0 Matrix.PosDef.one]
  simp; ring

private lemma signCounterexample_tiltedWeight_eq (M : Matrix (Fin 1) (Fin 1) ℝ) :
    tiltedParticleWeight signCounterexamplePriorWeight signCounterexampleParticle 0 M =
      signCounterexamplePriorWeight := by
  have hphi : gaussianTiltFactor (0 : EuclideanSpace ℝ (Fin 1)) M (signCounterexampleParticle 0) =
      gaussianTiltFactor (0 : EuclideanSpace ℝ (Fin 1)) M (signCounterexampleParticle 1) := by
    have hneg : signCounterexampleParticle 0 = -signCounterexampleParticle 1 := by
      ext i; fin_cases i; simp [signCounterexampleParticle, signCounterexampleVec]
    rw [gaussianTiltFactor_def, gaussianTiltFactor_def, quadTiltExponent_def,
      quadTiltExponent_def, hneg, sub_zero, sub_zero, map_neg, inner_neg_left,
      inner_neg_right, neg_neg]
  have hpos : gaussianTiltFactor (0 : EuclideanSpace ℝ (Fin 1)) M
      (signCounterexampleParticle 1) ≠ 0 :=
    (gaussianTiltFactor_pos (0 : EuclideanSpace ℝ (Fin 1)) M (signCounterexampleParticle 1)).ne'
  ext k; rw [tiltedParticleWeight_def, Fin.sum_univ_two, hphi]
  fin_cases k <;>
    simp only [signCounterexamplePriorWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, hphi]
  all_goals field_simp [hpos]; ring

private lemma signCounterexample_replicatorRHS_eq_zero (M : Matrix (Fin 1) (Fin 1) ℝ) (k : Fin 2) :
    replicatorRHS signCounterexamplePriorWeight signCounterexampleParticle 0 M k = 0 := by
  have hneg : signCounterexampleParticle 0 = -signCounterexampleParticle 1 := by
    ext i; fin_cases i; simp [signCounterexampleParticle, signCounterexampleVec]
  rw [replicatorRHS_def, Fin.sum_univ_two]
  fin_cases k <;>
    simp [signCounterexamplePriorWeight, hneg, sub_zero, map_neg, inner_neg_left, inner_neg_right]
  all_goals ring

private lemma signCounterexample_rate_formula (w₀ t : ℝ) :
    surrogateInfoGainRate signCounterexamplePriorWeight signCounterexampleQuadWeight
        signCounterexampleQuadNode signCounterexampleNoisePDF signCounterexampleNoiseEntropy
        (fun _ x ↦ x) (fun k ↦ signCounterexampleTraj k t) (fun _ ↦ w₀) =
      w₀ * (-2⁻¹ * Real.log
        (((1 + Real.exp (-2 * t ^ 2 - 2 * t)) / 2) *
          ((1 + Real.exp (-2 * t ^ 2 + 2 * t)) / 2))) := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext η; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : η 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  have hne_ft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hm1 : ∑ l : Fin 2, signCounterexamplePriorWeight l = 1 := by
    rw [Fin.sum_univ_two]; simp [signCounterexamplePriorWeight]; norm_num
  have hsum_η (k q : Fin 2) :
      (∑ η : Fin 1 → Bool,
          signCounterexamplePriorWeight k * signCounterexampleQuadWeight q *
            configWeight (fun _ : Fin 1 ↦ w₀) η *
            Real.log (diracQuadConfigLikelihood signCounterexamplePriorWeight
              signCounterexampleNoisePDF (fun _ x ↦ x) (fun l ↦ signCounterexampleTraj l t)
              (signCounterexampleQuadNode q) η k)) =
        (1 / 4 : ℝ) * w₀ *
          Real.log (diracQuadConfigLikelihood signCounterexamplePriorWeight
            signCounterexampleNoisePDF (fun _ x ↦ x) (fun l ↦ signCounterexampleTraj l t)
            (signCounterexampleQuadNode q) (fun _ ↦ true) k) := by
    rw [huniv, Finset.sum_pair hne_ft,
      log_diracQuadConfigLikelihood_const_false signCounterexampleNoisePDF (fun _ x ↦ x)
        (fun l ↦ signCounterexampleTraj l t) (signCounterexampleQuadNode q) k hm1,
      mul_zero, zero_add]
    have hcw : configWeight (fun _ : Fin 1 ↦ w₀) (fun _ ↦ true) = w₀ := by simp [configWeight_def]
    have hmk : signCounterexamplePriorWeight k = 1 / 2 := by
      fin_cases k <;> simp [signCounterexamplePriorWeight]
    have hsq : signCounterexampleQuadWeight q = 1 / 2 := by
      fin_cases q <;> simp [signCounterexampleQuadWeight]
    rw [hcw, hmk, hsq]; ring
  have hvec_arith (a b c : ℝ) :
      signCounterexampleVec a - signCounterexampleVec b + signCounterexampleVec c =
        signCounterexampleVec (a - b + c) := by ext i; fin_cases i; simp [signCounterexampleVec]
  have htraj0 : signCounterexampleTraj 0 t = signCounterexampleVec (-t) := by
    ext i; fin_cases i; simp [signCounterexampleTraj, signCounterexampleParticle,
      signCounterexampleVec]
  have htraj1 : signCounterexampleTraj 1 t = signCounterexampleVec t := by
    ext i; fin_cases i; simp [signCounterexampleTraj, signCounterexampleParticle,
      signCounterexampleVec]
  let c0 : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 : ℝ) ^ 2 / 2)
  have hc0_pos : 0 < c0 := by positivity
  have hlog_c0 : Real.log c0 = -signCounterexampleNoiseEntropy 0 := by
    rw [signCounterexampleNoiseEntropy_eq]; dsimp only [c0]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by positivity),
      Real.log_exp]; ring
  have hlik (k q : Fin 2) :
      diracQuadConfigLikelihood signCounterexamplePriorWeight signCounterexampleNoisePDF
          (fun _ x ↦ x) (fun l ↦ signCounterexampleTraj l t)
          (signCounterexampleQuadNode q) (fun _ ↦ true) k =
        c0 * ((1 + Real.exp (-2 * t ^ 2 + (if k = q then -2 * t else 2 * t))) / 2) := by
    rw [diracQuadConfigLikelihood_def, Fin.sum_univ_two]
    simp only [Fin.prod_univ_one, ↓reduceIte]
    fin_cases k <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, signCounterexamplePriorWeight,
        signCounterexampleQuadNode, Matrix.cons_val_zero, Matrix.cons_val_one, htraj0, htraj1,
        hvec_arith, signCounterexampleNoisePDF_vec, ↓reduceIte, zero_ne_one, one_ne_zero]
    · rw [show -(-t - -t + -1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 by ring,
        show -(-t - t + -1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 + (-2 * t ^ 2 + -2 * t) by ring,
        Real.exp_add]; dsimp only [c0]; ring
    · rw [show -(-t - -t + 1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 by ring,
        show -(-t - t + 1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 + (-2 * t ^ 2 + 2 * t) by ring,
        Real.exp_add]; dsimp only [c0]; ring
    · rw [show -(t - -t + -1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 + (-2 * t ^ 2 + 2 * t) by ring,
        show -(t - t + -1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 by ring,
        Real.exp_add]; dsimp only [c0]; ring
    · rw [show -(t - -t + 1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 + (-2 * t ^ 2 + -2 * t) by ring,
        show -(t - t + 1) ^ 2 / 2 = -(1 : ℝ) ^ 2 / 2 by ring,
        Real.exp_add]; dsimp only [c0]; ring
  rw [surrogateInfoGainRate_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, hsum_η, hlik, ↓reduceIte, Fin.isValue,
    zero_ne_one, one_ne_zero]
  rw [show -2 * t ^ 2 + -2 * t = -2 * t ^ 2 - 2 * t by ring,
    Real.log_mul hc0_pos.ne' (by positivity), Real.log_mul hc0_pos.ne' (by positivity), hlog_c0,
    Real.log_mul (by positivity) (by positivity)]; ring

private lemma signCounterexample_prod_le_three_add_exp (t : ℝ) :
    (1 + Real.exp (-2 * t ^ 2 - 2 * t)) * (1 + Real.exp (-2 * t ^ 2 + 2 * t)) ≤
      3 + Real.exp (-(2 * t) ^ 2) := by
  let s : ℝ := 2 * t
  have hprod_eq :
      (1 + Real.exp (-2 * t ^ 2 - 2 * t)) * (1 + Real.exp (-2 * t ^ 2 + 2 * t)) =
        1 + 2 * (Real.exp (-s ^ 2 / 2) * Real.cosh s) + Real.exp (-s ^ 2) := by
    rw [Real.cosh_eq, show -2 * t ^ 2 - 2 * t = -s ^ 2 / 2 + -s by dsimp only [s]; ring,
      show -2 * t ^ 2 + 2 * t = -s ^ 2 / 2 + s by dsimp only [s]; ring]
    calc (1 + Real.exp (-s ^ 2 / 2 + -s)) * (1 + Real.exp (-s ^ 2 / 2 + s))
        = 1 + Real.exp (-s ^ 2 / 2) * Real.exp (-s) + Real.exp (-s ^ 2 / 2) * Real.exp s +
            Real.exp ((-s ^ 2 / 2 + -s) + (-s ^ 2 / 2 + s)) := by
          rw [Real.exp_add (-s ^ 2 / 2 + -s) (-s ^ 2 / 2 + s),
            Real.exp_add (-s ^ 2 / 2) (-s), Real.exp_add (-s ^ 2 / 2) s]; ring
      _ = 1 + 2 * (Real.exp (-s ^ 2 / 2) * ((Real.exp s + Real.exp (-s)) / 2)) +
            Real.exp (-s ^ 2) := by
          rw [show (-s ^ 2 / 2 + -s) + (-s ^ 2 / 2 + s) = -s ^ 2 by ring]; ring
  have hcosh_bd : Real.exp (-s ^ 2 / 2) * Real.cosh s ≤ 1 := by
    calc Real.exp (-s ^ 2 / 2) * Real.cosh s
        ≤ Real.exp (-s ^ 2 / 2) * Real.exp (s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq s) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, show -s ^ 2 / 2 + s ^ 2 / 2 = 0 by ring, Real.exp_zero]
  linarith

private lemma signCounterexample_base_factor_nonneg (t : ℝ) :
    0 ≤ -2⁻¹ * Real.log
      (((1 + Real.exp (-2 * t ^ 2 - 2 * t)) / 2) * ((1 + Real.exp (-2 * t ^ 2 + 2 * t)) / 2)) := by
  have hexp : Real.exp (-(2 * t) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * t)])
  have hle1 : (((1 + Real.exp (-2 * t ^ 2 - 2 * t)) / 2) *
      ((1 + Real.exp (-2 * t ^ 2 + 2 * t)) / 2)) ≤ 1 := by
    linarith [signCounterexample_prod_le_three_add_exp t]
  have hlog := Real.log_nonpos (by positivity) hle1
  linarith

private lemma signCounterexample_base_factor_ge_on_half_one {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    -2⁻¹ * Real.log ((3 + Real.exp (-1)) / 4) ≤
      -2⁻¹ * Real.log
        (((1 + Real.exp (-2 * t ^ 2 - 2 * t)) / 2) *
          ((1 + Real.exp (-2 * t ^ 2 + 2 * t)) / 2)) := by
  have hexp : Real.exp (-(2 * t) ^ 2) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have hle : (((1 + Real.exp (-2 * t ^ 2 - 2 * t)) / 2) *
      ((1 + Real.exp (-2 * t ^ 2 + 2 * t)) / 2)) ≤ (3 + Real.exp (-1)) / 4 := by
    linarith [signCounterexample_prod_le_three_add_exp t]
  have hlog := Real.log_le_log (by positivity) hle
  linarith

/-- **Controlled-ODE / Gaussian / Gauss–Hermite sign-reversal witness**: on horizon $T = 1$ with
budget $K = 1$, standard normal sensor noise, exact two-point Gauss–Hermite quadrature, linear
controlled ODE $\dot{x}_k = \theta_k$ ($x_k(0) = 0$), reference trajectory
$x_{\mathrm{ref}} \equiv 0$, sensitivity $\dot{G} = I_1$ ($G(0) = 0$), accumulated Fisher
information `continuousAccumulatedFIM`, and symmetric tilted particle weights satisfying the
replicator ODE:
1. Both `signCounterexamplePolicyZero` ($w \equiv 0$, budget $0 \le 1$) and
   `signCounterexamplePolicyOne` ($w \equiv 1$, budget $1 \le 1$) are admissible.
2. Under the literal minus-sign minimization objective (`instDiracQuadObjective` and
   `tiltDiracQuadObjective`), $w \equiv 0$ achieves $0$, $w \equiv 1$ achieves a strictly positive
   value, and **every** measurable admissible policy $w$ satisfies
   $0 \le J(w) \le J(w \equiv 1)$, so minimizing $+J$ selects the zero-information inactive policy
   $w \equiv 0$.
3. Under the repaired minimization objective (`instDiracQuadMinObjective` and
   `tiltDiracQuadMinObjective`), $w \equiv 1$ achieves a strictly negative value $< 0$ and is the
   global minimizer over all measurable admissible policies. -/
theorem signCounterexample_inst_and_tilt_minimization_reversal :
    let m := signCounterexamplePriorWeight
    let θ_p := signCounterexampleParticle
    let θ_ref : EuclideanSpace ℝ (Fin 1) := ∑ k : Fin 2, m k • θ_p k
    let x_p := signCounterexampleTraj
    let G := signCounterexampleSensitivity
    let s_q := signCounterexampleQuadWeight
    let ξ_q := signCounterexampleQuadNode
    let p_ε := signCounterexampleNoisePDF
    let H_ε := signCounterexampleNoiseEntropy
    let h_obs : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let F_of (w : ℝ → Fin 1 → ℝ) :=
      continuousAccumulatedFIM w (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) G (fun _ ↦ 1)
    let w_zero := signCounterexamplePolicyZero
    let w_one := signCounterexamplePolicyOne
    (∑ k : Fin 2, m k = 1) ∧
    (θ_ref = 0) ∧
    (∀ k t, HasDerivAt (x_p k) (θ_p k) t ∧ x_p k 0 = 0) ∧
    (∀ t, HasDerivAt G (sensitivityRHS (fun _ ↦ 0) (fun _ ↦ 1) t (G t)) t ∧ G 0 = 0) ∧
    (∀ w t k, tiltedParticleWeight m θ_p θ_ref (F_of w t) k = m k ∧
      HasDerivAt (fun s ↦ tiltedParticleWeight m θ_p θ_ref (F_of w s) k)
        (replicatorRHS (tiltedParticleWeight m θ_p θ_ref (F_of w t)) θ_p θ_ref
          (fimRateMatrix w (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) G (fun _ ↦ 1) t) k) t) ∧
    (cumulativeBudget w_zero 1 = 0 ∧ cumulativeBudget w_one 1 = 1) ∧
    (instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_zero = 0 ∧
      tiltDiracQuadObjective 1 m θ_p θ_ref (F_of w_zero) s_q ξ_q p_ε H_ε h_obs x_p w_zero = 0) ∧
    (0 < instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_one ∧
      0 < tiltDiracQuadObjective 1 m θ_p θ_ref (F_of w_one) s_q ξ_q p_ε H_ε h_obs x_p w_one) ∧
    (∀ w : ℝ → Fin 1 → ℝ, Measurable w → (∀ t ∈ Icc (0 : ℝ) 1, w t 0 ∈ Icc (0 : ℝ) 1) →
      0 ≤ instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w ∧
      instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w ≤
        instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_one ∧
      instDiracQuadMinObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_one ≤
        instDiracQuadMinObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w ∧
      tiltDiracQuadMinObjective 1 m θ_p θ_ref (F_of w_one) s_q ξ_q p_ε H_ε h_obs x_p w_one ≤
        tiltDiracQuadMinObjective 1 m θ_p θ_ref (F_of w) s_q ξ_q p_ε H_ε h_obs x_p w) := by
  intro m θ_p θ_ref x_p G s_q ξ_q p_ε H_ε h_obs F_of w_zero w_one
  have hm1 : ∑ k : Fin 2, m k = 1 := by
    rw [Fin.sum_univ_two]; simp [m, signCounterexamplePriorWeight]; norm_num
  have hθ_ref : θ_ref = 0 := by
    ext i; fin_cases i
    simp [θ_ref, Fin.sum_univ_two, m, θ_p, signCounterexamplePriorWeight,
      signCounterexampleParticle, signCounterexampleVec]
  have hode : ∀ k t, HasDerivAt (x_p k) (θ_p k) t ∧ x_p k 0 = 0 := fun k t ↦
    ⟨((hasDerivAt_id t).smul_const (θ_p k)).congr_deriv (one_smul ℝ (θ_p k)),
      by simp [x_p, signCounterexampleTraj]⟩
  have hG : ∀ t, HasDerivAt G (sensitivityRHS (fun _ ↦ 0) (fun _ ↦ 1) t (G t)) t ∧ G 0 = 0 :=
    fun t ↦ ⟨((hasDerivAt_id t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv
      (by simp [sensitivityRHS_def]),
      by simp [G, signCounterexampleSensitivity]⟩
  have htilt_eq (w : ℝ → Fin 1 → ℝ) (t : ℝ) (k : Fin 2) :
      tiltedParticleWeight m θ_p θ_ref (F_of w t) k = m k := by
    rw [hθ_ref]; exact congrFun (signCounterexample_tiltedWeight_eq (F_of w t)) k
  have htilt_rep (w : ℝ → Fin 1 → ℝ) (t : ℝ) (k : Fin 2) :
      tiltedParticleWeight m θ_p θ_ref (F_of w t) k = m k ∧
        HasDerivAt (fun s ↦ tiltedParticleWeight m θ_p θ_ref (F_of w s) k)
          (replicatorRHS (tiltedParticleWeight m θ_p θ_ref (F_of w t)) θ_p θ_ref
            (fimRateMatrix w (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) G (fun _ ↦ 1) t) k) t := by
    refine ⟨htilt_eq w t k, ?_⟩
    have hfun : (fun s ↦ tiltedParticleWeight m θ_p θ_ref (F_of w s) k) = fun _ ↦ m k :=
      funext fun s ↦ htilt_eq w s k
    have hrhs : replicatorRHS (tiltedParticleWeight m θ_p θ_ref (F_of w t)) θ_p θ_ref
        (fimRateMatrix w (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) G (fun _ ↦ 1) t) k = 0 := by
      rw [show tiltedParticleWeight m θ_p θ_ref (F_of w t) = m from funext (htilt_eq w t), hθ_ref]
      exact signCounterexample_replicatorRHS_eq_zero _ k
    rw [hfun, hrhs]; exact hasDerivAt_const t (m k)
  have htilt_obj (w : ℝ → Fin 1 → ℝ) :
      tiltDiracQuadObjective 1 m θ_p θ_ref (F_of w) s_q ξ_q p_ε H_ε h_obs x_p w =
        instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w := by
    rw [tiltDiracQuadObjective_def, instDiracQuadObjective_def]
    refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..1, f t) (funext fun t ↦ ?_)
    rw [tiltDiracQuadIntegrand_def, instDiracQuadIntegrand_def,
      show tiltedParticleWeight m θ_p θ_ref (F_of w t) = m from funext (htilt_eq w t)]
  have hbud : cumulativeBudget w_zero 1 = 0 ∧ cumulativeBudget w_one 1 = 1 := by
    simp [cumulativeBudget_def, w_zero, w_one, signCounterexamplePolicyZero,
      signCounterexamplePolicyOne]
  let g_base (t : ℝ) : ℝ :=
    -2⁻¹ * Real.log
      (((1 + Real.exp (-2 * t ^ 2 - 2 * t)) / 2) * ((1 + Real.exp (-2 * t ^ 2 + 2 * t)) / 2))
  have hg_cont : Continuous g_base :=
    continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦ by positivity)
  have hrate_w (w : ℝ → Fin 1 → ℝ) (t : ℝ) :
      instDiracQuadIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t = w t 0 * g_base t := by
    rw [instDiracQuadIntegrand_def, show w t = fun _ ↦ w t 0 by ext i; fin_cases i; rfl]
    exact signCounterexample_rate_formula (w t 0) t
  have hzero_obj : instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_zero = 0 := by
    rw [instDiracQuadObjective_def]
    simp [hrate_w, w_zero, signCounterexamplePolicyZero]
  have hone_pos : 0 < instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_one := by
    rw [instDiracQuadObjective_def]
    simp_rw [hrate_w, w_one, signCounterexamplePolicyOne, one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1)]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), g_base t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
        signCounterexample_base_factor_nonneg t
    let c₀ : ℝ := -2⁻¹ * Real.log ((3 + Real.exp (-1)) / 4)
    have hc₀_pos : 0 < c₀ := by
      have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hlog_neg : Real.log ((3 + Real.exp (-1)) / 4) < 0 :=
        Real.log_neg (by positivity) (by linarith)
      dsimp only [c₀]; linarith
    have h2 : (1 / 2 : ℝ) * c₀ ≤ ∫ t in (1 / 2 : ℝ)..1, g_base t := by
      calc (1 / 2 : ℝ) * c₀
          = ∫ _ in (1 / 2 : ℝ)..1, c₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in (1 / 2 : ℝ)..1, g_base t :=
              intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                (hg_cont.intervalIntegrable (1 / 2) 1) fun _ ht ↦
                  signCounterexample_base_factor_ge_on_half_one ht
    linarith
  refine ⟨hm1, hθ_ref, hode, hG, htilt_rep, hbud, ⟨hzero_obj, by rw [htilt_obj, hzero_obj]⟩,
    ⟨hone_pos, by rw [htilt_obj]; exact hone_pos⟩, fun w hw_meas hw_mem ↦ ?_⟩
  have hint_w : IntervalIntegrable (fun t ↦ w t 0 * g_base t) volume 0 1 := by
    refine (hg_cont.intervalIntegrable 0 1).mono_fun'
      (((measurable_pi_apply 0).comp hw_meas).mul hg_cont.measurable).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hwt := hw_mem t (Ioc_subset_Icc_self ht)
    have hgb := signCounterexample_base_factor_nonneg t
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg hwt.1 hgb)]
    exact mul_le_of_le_one_left hgb hwt.2
  have hw_nonneg : 0 ≤ instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w := by
    rw [instDiracQuadObjective_def]; simp_rw [hrate_w]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      mul_nonneg (hw_mem t ht).1 (signCounterexample_base_factor_nonneg t)
  have hw_le_one : instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w ≤
      instDiracQuadObjective 1 m s_q ξ_q p_ε H_ε h_obs x_p w_one := by
    rw [instDiracQuadObjective_def, instDiracQuadObjective_def]
    simp_rw [hrate_w, w_one, signCounterexamplePolicyOne, one_mul]
    exact intervalIntegral.integral_mono_on zero_le_one hint_w (hg_cont.intervalIntegrable 0 1)
      fun t ht ↦ mul_le_of_le_one_left (signCounterexample_base_factor_nonneg t) (hw_mem t ht).2
  refine ⟨hw_nonneg, hw_le_one, ?_, ?_⟩
  · rw [instDiracQuadMinObjective_eq_neg, instDiracQuadMinObjective_eq_neg]; linarith
  · rw [tiltDiracQuadMinObjective_eq_neg, tiltDiracQuadMinObjective_eq_neg, htilt_obj, htilt_obj]
    linarith

end SignCounterexample

end Papers.arxiv_2603_26431
