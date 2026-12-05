module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.BoundaryAndExpectation
public import Papers.arxiv_2605_20004.CoefficientClasses
public import Papers.arxiv_2605_20004.DirichletToNeumann
public import Papers.arxiv_2605_20004.RadialDNCounterexamples
public import Papers.arxiv_2605_20004.SmoothCoefficientDN

import all Papers.arxiv_2605_20004.DirichletToNeumann
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Non-Recovery of Mean Potentials from Finite Hierarchies of DN Moments

Finitely supported random nonnegative real-analytic radial potentials $q_A, q_B$ on
$B(0, 1) \subset \mathbb{R}^3$ matching in all real bilinear and complex sesquilinear
Dirichlet-to-Neumann moments up to any order $M \ge 1$ with $\mathbb{E} q_A \ne \mathbb{E} q_B$,
together with the $M = 2$ covariance corollary, in Lean with standard axioms for Cătălin I.
Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`).

## Main declarations

* `finiteMomentLam`, `finiteMomentMeasureA`, `finiteMomentMeasureB`, `finiteMomentMeasure`,
  `finiteMomentPotA`, `finiteMomentPotB`: finitely supported radial potentials and coupling law.
* `isUniformlyCNBoundedPotential_finiteMomentPotA`,
  `isUniformlyCNBoundedPotential_finiteMomentPotB`, `hasWeakOpExpectation_finiteMomentPotA`,
  `hasWeakOpExpectation_finiteMomentPotB`: uniform $C^N$-boundedness and weak integrability.
* `finiteMomentPot_real_moments_eq`, `finiteMomentPot_complex_moments_eq`,
  `meanSmoothNonnegPotential_finiteMomentPot_ne`: matching DN moments and distinct means.
* `finite_dn_moments_counterexample`, `dnCovariance_eq_ne_mean_exists`: main results.

## Source correspondence

* `\label{thm:finite-DN-moments-not-enough}`,
  `\label{sec:finite-DN-moments}`: `finiteMomentMeasureA`, `finiteMomentMeasureB`,
  `finiteMomentMeasure`, `finiteMomentPotA`, `finiteMomentPotB`, `finiteMomentPot_real_moments_eq`,
  `finiteMomentPot_complex_moments_eq`, `meanSmoothNonnegPotential_finiteMomentPot_ne`,
  `finite_dn_moments_counterexample`, `dnCovariance_eq_ne_mean_exists`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Polynomial Set TopologicalSpace
open scoped ENNReal NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Vandermonde Null Vector and Probability Weight Decomposition -/

private def momentNodes (M : ℕ) (j : Fin (M + 2)) : ℝ := ((j : ℕ) + 1 : ℝ) ^ 2
private lemma injective_momentNodes (M : ℕ) : Function.Injective (momentNodes M) := fun i j h ↦
  Fin.ext (Nat.succ.inj (by exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp h))
private def vandermondeCoeff (M : ℕ) (j : Fin (M + 2)) : ℝ :=
  (∏ k ∈ Finset.univ.erase j, (momentNodes M j - momentNodes M k))⁻¹
private lemma vandermondeCoeff_ne_zero (M : ℕ) (j : Fin (M + 2)) : vandermondeCoeff M j ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hk ↦
    sub_ne_zero.mpr ((injective_momentNodes M).ne (Finset.ne_of_mem_erase hk).symm))
private lemma sum_vandermondeCoeff_mul_pow (M : ℕ) {m : ℕ} (hm : m ≤ M) :
    ∑ j : Fin (M + 2), vandermondeCoeff M j * momentNodes M j ^ m = 0 := by
  have hdeg : ((Polynomial.X : ℝ[X]) ^ m).degree <
      ((Finset.univ : Finset (Fin (M + 2))).card : ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_fin]; exact_mod_cast (by omega : m < M + 2)
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) (v := momentNodes M)
    (injective_momentNodes M).injOn hdeg
  have hcoeff : ((Polynomial.X : ℝ[X]) ^ m).coeff
      ((Finset.univ : Finset (Fin (M + 2))).card - 1) = 0 := by
    rw [Finset.card_fin, Polynomial.coeff_X_pow, ite_eq_right_iff]; intro; omega
  rw [hcoeff] at hlag; symm
  refine hlag.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [div_eq_mul_inv, mul_comm, vandermondeCoeff]
private def posWeight (M : ℕ) (j : Fin (M + 2)) : ℝ := max (vandermondeCoeff M j) 0
private def negWeight (M : ℕ) (j : Fin (M + 2)) : ℝ := max (-vandermondeCoeff M j) 0
private def totalPosMass (M : ℕ) : ℝ := ∑ j : Fin (M + 2), posWeight M j
private lemma posWeight_sub_negWeight (M : ℕ) (j : Fin (M + 2)) :
    posWeight M j - negWeight M j = vandermondeCoeff M j := by
  rcases le_total (vandermondeCoeff M j) 0 with hc | hc
  · simp [posWeight, negWeight, max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]
  · simp [posWeight, negWeight, max_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]
private lemma sum_negWeight_eq_totalPosMass (M : ℕ) :
    ∑ j : Fin (M + 2), negWeight M j = totalPosMass M := by
  have h0 := sum_vandermondeCoeff_mul_pow M (Nat.zero_le M)
  simp only [pow_zero, mul_one] at h0
  have hsub : (∑ j : Fin (M + 2), posWeight M j) - (∑ j : Fin (M + 2), negWeight M j) = 0 := by
    rw [← Finset.sum_sub_distrib]; simpa only [posWeight_sub_negWeight] using h0
  exact (sub_eq_zero.mp hsub).symm
private lemma totalPosMass_pos (M : ℕ) : 0 < totalPosMass M := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) fun hzero ↦ ?_
  have hpos0 : posWeight M 0 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    le_max_right _ _).mp hzero.symm 0 (Finset.mem_univ 0)
  have hneg0 : negWeight M 0 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    le_max_right _ _).mp ((sum_negWeight_eq_totalPosMass M).trans hzero.symm) 0 (Finset.mem_univ 0)
  exact vandermondeCoeff_ne_zero M 0 (by rw [← posWeight_sub_negWeight, hpos0, hneg0, sub_zero])
private def probWeight (b : Bool) (M : ℕ) (j : Fin (M + 2)) : ℝ :=
  cond b (negWeight M j) (posWeight M j) / totalPosMass M
private lemma probWeight_nonneg (b : Bool) (M : ℕ) (j : Fin (M + 2)) : 0 ≤ probWeight b M j := by
  cases b <;> exact div_nonneg (le_max_right _ _) (totalPosMass_pos M).le
private lemma sum_probWeight (b : Bool) (M : ℕ) : ∑ j : Fin (M + 2), probWeight b M j = 1 := by
  cases b <;> simp only [probWeight, Bool.cond_false, Bool.cond_true, ← Finset.sum_div,
    sum_negWeight_eq_totalPosMass] <;> exact div_self (totalPosMass_pos M).ne'
private lemma sum_probWeight_mul_pow (M : ℕ) {m : ℕ} (hm : m ≤ M) :
    ∑ j : Fin (M + 2), probWeight false M j * momentNodes M j ^ m =
      ∑ j : Fin (M + 2), probWeight true M j * momentNodes M j ^ m := by
  refine sub_eq_zero.mp ?_; rw [← Finset.sum_sub_distrib]
  have hfac (j : Fin (M + 2)) :
      probWeight false M j * momentNodes M j ^ m - probWeight true M j * momentNodes M j ^ m =
        (totalPosMass M)⁻¹ * (vandermondeCoeff M j * momentNodes M j ^ m) := by
    simp only [probWeight, Bool.cond_false, Bool.cond_true, div_eq_mul_inv]
    rw [← posWeight_sub_negWeight M j]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hfac j, ← Finset.mul_sum,
    sum_vandermondeCoeff_mul_pow M hm, mul_zero]
private lemma probWeight_zero_ne (M : ℕ) : probWeight false M 0 ≠ probWeight true M 0 := fun h ↦ by
  have hdiv : vandermondeCoeff M 0 / totalPosMass M = 0 := by
    simpa only [probWeight, Bool.cond_false, Bool.cond_true, ← sub_div, posWeight_sub_negWeight]
      using sub_eq_zero.mpr h
  rcases div_eq_zero_iff.mp hdiv with hc | hZ
  · exact vandermondeCoeff_ne_zero M 0 hc
  · exact (totalPosMass_pos M).ne' hZ
private lemma sum_probWeight_eval {R : Type*} [CommRing R] [Algebra ℝ R] (M : ℕ) {P : R[X]}
    (hP : P.natDegree ≤ M) :
    ∑ j : Fin (M + 2), algebraMap ℝ R (probWeight false M j) *
        P.eval (algebraMap ℝ R (momentNodes M j)) =
      ∑ j : Fin (M + 2), algebraMap ℝ R (probWeight true M j) *
        P.eval (algebraMap ℝ R (momentNodes M j)) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hpow := congrArg (algebraMap ℝ R)
    (sum_probWeight_mul_pow M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm) |>.trans hP))
  simp only [map_sum, map_mul, map_pow] at hpow
  simpa only [Finset.mul_sum, mul_left_comm] using congrArg (P.coeff m * ·) hpow

/-! ### 2. Product Probability Space and Finite Radial Potential Families -/

/-- Spectral parameter $\lambda_M = 2(M + 3)$ chosen strictly above $2 N_j = 2(j + 1)$ for all
$j \in \{0, \dots, M + 1\}$. -/
def finiteMomentLam (M : ℕ) : ℝ := 2 * ((M : ℝ) + 3)
theorem finiteMomentLam_def (M : ℕ) : finiteMomentLam M = 2 * ((M : ℝ) + 3) := by rfl

private lemma two_mul_succ_lt_finiteMomentLam (M : ℕ) (j : Fin (M + 2)) :
    2 * (((j : ℕ) + 1 : ℕ) : ℝ) < finiteMomentLam M := by
  have hj : ((j : ℕ) : ℝ) < (M : ℝ) + 2 := by exact_mod_cast j.isLt
  rw [finiteMomentLam_def]; push_cast; linarith
private def finWeightMeasure {n : ℕ} (w : Fin n → ℝ) : Measure (Fin n) :=
  ∑ j : Fin n, ENNReal.ofReal (w j) • Measure.dirac j
private lemma measure_finset_sum_univ {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) : (∑ i ∈ s, ν i) Set.univ = ∑ i ∈ s, ν i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma isProbabilityMeasure_finWeightMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j : Fin n, w j = 1) :
    IsProbabilityMeasure (finWeightMeasure w) := ⟨by
  rw [finWeightMeasure, measure_finset_sum_univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw j, hsum, ENNReal.ofReal_one]⟩
private lemma integral_finWeightMeasure_aux {n : ℕ} (w : Fin n → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset (Fin n)) (f : Fin n → E) :
    ∫ j, f j ∂(∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac j) =
      ∑ j ∈ s, (ENNReal.ofReal (w j)).toReal • f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac a) := ⟨by simp⟩
      have : IsFiniteMeasure (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac j) := ⟨by
        rw [measure_finset_sum_univ]; exact ENNReal.sum_lt_top.mpr fun j _ ↦ by simp⟩
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_dirac, ih]
private lemma integral_finWeightMeasure {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Fin n → E) :
    ∫ j, f j ∂(finWeightMeasure w) = ∑ j : Fin n, w j • f j := by
  rw [finWeightMeasure, integral_finWeightMeasure_aux]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.toReal_ofReal (hw j)]

/-- First marginal probability measure on `Fin (M + 2)` from the positive part of the
Vandermonde null vector. -/
def finiteMomentMeasureA (M : ℕ) : Measure (Fin (M + 2)) := finWeightMeasure (probWeight false M)

/-- Second marginal probability measure on `Fin (M + 2)` from the negative part of the
Vandermonde null vector. -/
def finiteMomentMeasureB (M : ℕ) : Measure (Fin (M + 2)) := finWeightMeasure (probWeight true M)

/-- Joint product probability measure on `Fin (M + 2) × Fin (M + 2)` coupling the two radial
potential laws. -/
def finiteMomentMeasure (M : ℕ) : Measure (Fin (M + 2) × Fin (M + 2)) :=
  (finiteMomentMeasureA M).prod (finiteMomentMeasureB M)

instance instIsProbabilityMeasureFiniteMomentMeasureA (M : ℕ) :
    IsProbabilityMeasure (finiteMomentMeasureA M) :=
  isProbabilityMeasure_finWeightMeasure (probWeight_nonneg false M) (sum_probWeight false M)
instance instIsProbabilityMeasureFiniteMomentMeasureB (M : ℕ) :
    IsProbabilityMeasure (finiteMomentMeasureB M) :=
  isProbabilityMeasure_finWeightMeasure (probWeight_nonneg true M) (sum_probWeight true M)
instance instIsProbabilityMeasureFiniteMomentMeasure (M : ℕ) :
    IsProbabilityMeasure (finiteMomentMeasure M) :=
  ⟨by rw [finiteMomentMeasure, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ,
    measure_univ, mul_one]⟩

private lemma integral_finiteMomentMeasure_fst {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : ℕ) (f : Fin (M + 2) → E) :
    ∫ ω, f ω.1 ∂(finiteMomentMeasure M) = ∑ j : Fin (M + 2), probWeight false M j • f j := by
  rw [finiteMomentMeasure, integral_prod (fun ω : Fin (M + 2) × Fin (M + 2) ↦ f ω.1)
    Integrable.of_finite]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_finWeightMeasure (probWeight_nonneg false M) f
private lemma integral_finiteMomentMeasure_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : ℕ) (f : Fin (M + 2) → E) :
    ∫ ω, f ω.2 ∂(finiteMomentMeasure M) = ∑ j : Fin (M + 2), probWeight true M j • f j := by
  rw [finiteMomentMeasure, integral_prod_symm (fun ω : Fin (M + 2) × Fin (M + 2) ↦ f ω.2)
    Integrable.of_finite]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_finWeightMeasure (probWeight_nonneg true M) f
private def finiteMomentPotentialAt (M : ℕ) (j : Fin (M + 2)) :
    SmoothNonnegPotential (unitBallOpens 3) :=
  radialPotential (n := 3) (lam := finiteMomentLam M) (N := (j : ℕ) + 1)
    (by omega) (two_mul_succ_lt_finiteMomentLam M j)

/-- First random smooth nonnegative radial potential $q_A(\omega) = Q_{\omega_1 + 1}$ on
$B(0, 1) \subset \mathbb{R}^3$. -/
def finiteMomentPotA (M : ℕ) (ω : Fin (M + 2) × Fin (M + 2)) :
    SmoothNonnegPotential (unitBallOpens 3) := finiteMomentPotentialAt M ω.1

/-- Second random smooth nonnegative radial potential $q_B(\omega) = Q_{\omega_2 + 1}$ on
$B(0, 1) \subset \mathbb{R}^3$. -/
def finiteMomentPotB (M : ℕ) (ω : Fin (M + 2) × Fin (M + 2)) :
    SmoothNonnegPotential (unitBallOpens 3) := finiteMomentPotentialAt M ω.2

private lemma finiteMomentPotentialAt_analytic (M : ℕ) (j : Fin (M + 2)) :
    ∃ R : ℝ, 1 < R ∧ ∃ g : Euc3 → ℝ,
      AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
      (∀ x y : Euc3, ‖x‖ = ‖y‖ → g x = g y) ∧
      (∀ x ∈ closedBall (0 : Euc3) 1, (finiteMomentPotentialAt M j).eval x = g x) := by
  obtain ⟨R, hR, hAn, hnn, hev⟩ := exists_ball_analyticOnNhd_radialPotential (n := 3)
    (lam := finiteMomentLam M) (N := (j : ℕ) + 1) (by omega)
    (two_mul_succ_lt_finiteMomentLam M j)
  exact ⟨R, hR, radialPotentialFun (finiteMomentLam M) ((j : ℕ) + 1), hAn, hnn,
    fun x y hxy ↦ by rw [radialPotentialFun_apply, radialPotentialFun_apply, hxy], hev⟩

/-- Every realization of `finiteMomentPotA M` is radial and real-analytic on an open ball strictly
containing $\overline{B}(0, 1) \subset \mathbb{R}^3$. -/
theorem finiteMomentPotA_analytic (M : ℕ) (ω : Fin (M + 2) × Fin (M + 2)) :
    ∃ R : ℝ, 1 < R ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x‖ = ‖y‖ → g x = g y) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (finiteMomentPotA M ω).eval x = g x) :=
  finiteMomentPotentialAt_analytic M ω.1

/-- Every realization of `finiteMomentPotB M` is radial and real-analytic on an open ball strictly
containing $\overline{B}(0, 1) \subset \mathbb{R}^3$. -/
theorem finiteMomentPotB_analytic (M : ℕ) (ω : Fin (M + 2) × Fin (M + 2)) :
    ∃ R : ℝ, 1 < R ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x‖ = ‖y‖ → g x = g y) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (finiteMomentPotB M ω).eval x = g x) :=
  finiteMomentPotentialAt_analytic M ω.2

private lemma isUniformlyCNBoundedPotential_of_finite {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] [Finite 𝒳] [Nonempty 𝒳] (μ : Measure 𝒳)
    (q : 𝒳 → SmoothNonnegPotential (unitBallOpens 3)) :
    IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) μ q := by
  classical
  refine ⟨measurable_of_finite _, fun N ↦ ?_⟩
  let _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  let g : 𝒳 → ℝ := fun ω ↦ (q ω).toSmooth.cNorm (isBounded_unitBallOpens 3) N
  exact ⟨Finset.univ.sup' Finset.univ_nonempty g,
    Eventually.of_forall fun ω ↦ Finset.le_sup' g (Finset.mem_univ ω)⟩

/-- Uniform $C^N(\overline{B(0, 1)})$-boundedness of `finiteMomentPotA M`. -/
theorem isUniformlyCNBoundedPotential_finiteMomentPotA (M : ℕ) :
    IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) (finiteMomentMeasure M)
      (finiteMomentPotA M) := isUniformlyCNBoundedPotential_of_finite _ _

/-- Uniform $C^N(\overline{B(0, 1)})$-boundedness of `finiteMomentPotB M`. -/
theorem isUniformlyCNBoundedPotential_finiteMomentPotB (M : ℕ) :
    IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) (finiteMomentMeasure M)
      (finiteMomentPotB M) := isUniformlyCNBoundedPotential_of_finite _ _

/-- Weak operator integrability of $\omega \mapsto \Lambda_{q_A(\omega)}$ under
`finiteMomentMeasure M`. -/
theorem hasWeakOpExpectation_finiteMomentPotA (M : ℕ) :
    HasWeakOpExpectation (finiteMomentMeasure M)
      (fun ω ↦ (finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) :=
  HasWeakOpExpectation.of_integrable_norm
    (fun _ _ ↦ (measurable_of_finite _).aestronglyMeasurable) Integrable.of_finite

/-- Weak operator integrability of $\omega \mapsto \Lambda_{q_B(\omega)}$ under
`finiteMomentMeasure M`. -/
theorem hasWeakOpExpectation_finiteMomentPotB (M : ℕ) :
    HasWeakOpExpectation (finiteMomentMeasure M)
      (fun ω ↦ (finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) :=
  HasWeakOpExpectation.of_integrable_norm
    (fun _ _ ↦ (measurable_of_finite _).aestronglyMeasurable) Integrable.of_finite

/-! ### 3. Equality of Real and Complex DN Moments and Distinct Mean Potentials -/

private lemma finiteMomentPotentialAt_dnMap_apply (M : ℕ) (j : Fin (M + 2))
    (f g : BoundaryTraceSpace (unitBallOpens 3)) :
    (finiteMomentPotentialAt M j).dnMap (isBounded_unitBallOpens 3) f g =
      radialDNBaseA 3 (finiteMomentLam M) f g -
        momentNodes M j * radialDNSlopeB 3 (finiteMomentLam M) f g := by
  have hdn := dnMap_radialPotential_eq_sub_sq_smul (n := 3) (by omega)
    (N := (j : ℕ) + 1) (by omega) (two_mul_succ_lt_finiteMomentLam M j)
  have hfg := congrArg (fun T : BoundaryTraceSpace (unitBallOpens 3) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens 3)) ↦ T f g) hdn
  simp only [sub_apply, smul_apply, smul_eq_mul] at hfg; exact hfg.trans (by simp [momentNodes])
private lemma sesquilinearPairing_finiteMomentPotentialAt (M : ℕ) (j : Fin (M + 2))
    (f g : ComplexBoundaryTraceSpace (unitBallOpens 3)) :
    sesquilinearPairing ((finiteMomentPotentialAt M j).dnMap (isBounded_unitBallOpens 3)) f g =
      sesquilinearPairing (radialDNBaseA 3 (finiteMomentLam M)) f g -
        (momentNodes M j : ℂ) * sesquilinearPairing (radialDNSlopeB 3 (finiteMomentLam M)) f g := by
  have hdn := dnMap_radialPotential_eq_sub_sq_smul (n := 3) (by omega)
    (N := (j : ℕ) + 1) (by omega) (two_mul_succ_lt_finiteMomentLam M j)
  have hfg := congrArg (fun T : BoundaryTraceSpace (unitBallOpens 3) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens 3)) ↦ sesquilinearPairing T f g) hdn
  rw [sesquilinearPairing_sub_op, sesquilinearPairing_smul_op] at hfg
  exact hfg.trans (by simp [momentNodes])
private lemma cond_star_sub_real_mul (flag : Bool) (a b : ℂ) (s : ℝ) :
    cond flag star id (a - (s : ℂ) * b) = cond flag star id a - (s : ℂ) * cond flag star id b := by
  cases flag <;> simp [Complex.conj_ofReal, mul_comm]
private lemma natDegree_prod_C_sub_C_mul_X_le {R : Type*} [CommRing R] {r : ℕ} (a b : Fin r → R) :
    (∏ j : Fin r, (Polynomial.C (a j) - Polynomial.C (b j) * Polynomial.X)).natDegree ≤ r := by
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin r ↦ (1 : ℕ)) fun j _ ↦ ?_).trans (by simp)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le)))
private lemma prod_sub_mul_eq_eval {R : Type*} [CommRing R] {r : ℕ} (a b : Fin r → R) (x : R) :
    (∏ j : Fin r, (a j - x * b j)) =
      (∏ j : Fin r, (Polynomial.C (a j) - Polynomial.C (b j) * Polynomial.X)).eval x := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_comm]
private lemma integral_finiteMomentMeasure_fst_eq_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : ℕ) (fA fB : Fin (M + 2) × Fin (M + 2) → E)
    (g : Fin (M + 2) → E) (hA : ∀ ω, fA ω = g ω.1) (hB : ∀ ω, fB ω = g ω.2)
    (heq : ∑ k : Fin (M + 2), probWeight false M k • g k =
      ∑ k : Fin (M + 2), probWeight true M k • g k) :
    ∫ ω, fA ω ∂(finiteMomentMeasure M) = ∫ ω, fB ω ∂(finiteMomentMeasure M) :=
  (integral_congr_ae (Eventually.of_forall hA)).trans
    ((integral_finiteMomentMeasure_fst M g).trans
      (heq.trans ((integral_finiteMomentMeasure_snd M g).symm.trans
        (integral_congr_ae (Eventually.of_forall hB)).symm)))

/-- Equality of all $r$-fold real bilinear DN moments of `finiteMomentPotA M` and
`finiteMomentPotB M` for $r \le M$. -/
theorem finiteMomentPot_real_moments_eq (M : ℕ) {r : ℕ} (hr : r ≤ M)
    (f g : Fin r → BoundaryTraceSpace (unitBallOpens 3)) :
    (∫ ω, ∏ j : Fin r, (finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) (f j) (g j)
        ∂(finiteMomentMeasure M)) =
      ∫ ω, ∏ j : Fin r, (finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) (f j) (g j)
        ∂(finiteMomentMeasure M) := by
  let α : Fin r → ℝ := fun j ↦ radialDNBaseA 3 (finiteMomentLam M) (f j) (g j)
  let β : Fin r → ℝ := fun j ↦ radialDNSlopeB 3 (finiteMomentLam M) (f j) (g j)
  let P : ℝ[X] := ∏ j : Fin r, (Polynomial.C (α j) - Polynomial.C (β j) * Polynomial.X)
  have hev (k : Fin (M + 2)) :
      (∏ j : Fin r, (finiteMomentPotentialAt M k).dnMap (isBounded_unitBallOpens 3) (f j) (g j)) =
        P.eval (momentNodes M k) :=
    (Finset.prod_congr rfl fun j _ ↦ finiteMomentPotentialAt_dnMap_apply M k (f j) (g j)).trans
      (prod_sub_mul_eq_eval α β (momentNodes M k))
  refine integral_finiteMomentMeasure_fst_eq_snd M _ _ (fun k ↦ P.eval (momentNodes M k))
    (fun ω ↦ hev ω.1) (fun ω ↦ hev ω.2) ?_
  simpa only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] using
    sum_probWeight_eval (R := ℝ) M ((natDegree_prod_C_sub_C_mul_X_le α β).trans hr)

/-- Equality of all $r$-fold complex sesquilinear DN moments of `finiteMomentPotA M` and
`finiteMomentPotB M` for $r \le M$ and arbitrary conjugation flags `conjFlag : Fin r → Bool`. -/
theorem finiteMomentPot_complex_moments_eq (M : ℕ) {r : ℕ} (hr : r ≤ M)
    (f g : Fin r → ComplexBoundaryTraceSpace (unitBallOpens 3)) (conjFlag : Fin r → Bool) :
    (∫ ω, ∏ j : Fin r, cond (conjFlag j) star id
        (sesquilinearPairing ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3))
          (f j) (g j)) ∂(finiteMomentMeasure M)) =
      ∫ ω, ∏ j : Fin r, cond (conjFlag j) star id
        (sesquilinearPairing ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3))
          (f j) (g j)) ∂(finiteMomentMeasure M) := by
  let α : Fin r → ℂ := fun j ↦ cond (conjFlag j) star id
    (sesquilinearPairing (radialDNBaseA 3 (finiteMomentLam M)) (f j) (g j))
  let β : Fin r → ℂ := fun j ↦ cond (conjFlag j) star id
    (sesquilinearPairing (radialDNSlopeB 3 (finiteMomentLam M)) (f j) (g j))
  let P : ℂ[X] := ∏ j : Fin r, (Polynomial.C (α j) - Polynomial.C (β j) * Polynomial.X)
  have hev (k : Fin (M + 2)) :
      (∏ j : Fin r, cond (conjFlag j) star id
        (sesquilinearPairing ((finiteMomentPotentialAt M k).dnMap (isBounded_unitBallOpens 3))
          (f j) (g j))) = P.eval (momentNodes M k : ℂ) :=
    (Finset.prod_congr rfl fun j _ ↦
      (congrArg (cond (conjFlag j) star id)
        (sesquilinearPairing_finiteMomentPotentialAt M k (f j) (g j))).trans
        (cond_star_sub_real_mul (conjFlag j) _ _ (momentNodes M k))).trans
      (prod_sub_mul_eq_eval α β (momentNodes M k : ℂ))
  refine integral_finiteMomentMeasure_fst_eq_snd M _ _ (fun k ↦ P.eval (momentNodes M k : ℂ))
    (fun ω ↦ hev ω.1) (fun ω ↦ hev ω.2) ?_
  simpa only [Complex.real_smul, Complex.coe_algebraMap] using
    sum_probWeight_eval (R := ℂ) M ((natDegree_prod_C_sub_C_mul_X_le α β).trans hr)

private lemma finiteMomentPotentialAt_zero_eval_zero_pos (M : ℕ) :
    0 < (finiteMomentPotentialAt M 0).eval 0 := by
  have hlam2 : 2 < finiteMomentLam M := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; rw [finiteMomentLam_def]; linarith
  have hpot : finiteMomentPotentialAt M 0 = radialPotential (n := 3) le_rfl
      (by simpa only [Nat.cast_one, mul_one] using hlam2 :
        2 * ((1 : ℕ) : ℝ) < finiteMomentLam M) := by
    simp only [finiteMomentPotentialAt, Fin.val_zero, zero_add]
  rw [hpot, radialPotential_one_zero hlam2, finiteMomentLam_def]
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hnum : 0 < 2 * ((M : ℝ) + 3) - 2 := by linarith
  have hden : 0 < 2 * ((M : ℝ) + 3) + 2 := by linarith
  positivity
private lemma sum_eval_zero_eq_zero_term (M : ℕ) (w : Fin (M + 2) → ℝ) :
    ∑ k : Fin (M + 2), w k • (finiteMomentPotentialAt M k).eval 0 =
      w 0 * (finiteMomentPotentialAt M 0).eval 0 := by
  simp only [smul_eq_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (M + 2)))]
  rw [Finset.sum_eq_zero fun k hk ↦ by
    have hkpos : 0 < (k : ℕ) := Fin.pos_of_ne_zero (Finset.ne_of_mem_erase hk)
    have hz : (finiteMomentPotentialAt M k).eval 0 = 0 := radialPotential_zero_of_two_le (n := 3)
      (by omega : 2 ≤ (k : ℕ) + 1) (two_mul_succ_lt_finiteMomentLam M k)
    rw [hz, mul_zero], add_zero]

/-- The random potentials `finiteMomentPotA M` and `finiteMomentPotB M` have distinct mean
potentials $\mathbb{E} q_A \ne \mathbb{E} q_B$ (they differ at the origin). -/
theorem meanSmoothNonnegPotential_finiteMomentPot_ne (M : ℕ) :
    meanSmoothNonnegPotential (isBounded_unitBallOpens 3)
        (isUniformlyCNBoundedPotential_finiteMomentPotA M) ≠
      meanSmoothNonnegPotential (isBounded_unitBallOpens 3)
        (isUniformlyCNBoundedPotential_finiteMomentPotB M) := by
  intro heq
  have h0 := congrArg (fun q : SmoothNonnegPotential (unitBallOpens 3) ↦ q.eval 0) heq
  rw [meanSmoothNonnegPotential_eval, meanSmoothNonnegPotential_eval] at h0
  have hA : (∫ ω, (finiteMomentPotA M ω).eval 0 ∂(finiteMomentMeasure M)) =
      probWeight false M 0 * (finiteMomentPotentialAt M 0).eval 0 :=
    (integral_finiteMomentMeasure_fst M fun k ↦ (finiteMomentPotentialAt M k).eval 0).trans
      (sum_eval_zero_eq_zero_term M (probWeight false M))
  have hB : (∫ ω, (finiteMomentPotB M ω).eval 0 ∂(finiteMomentMeasure M)) =
      probWeight true M 0 * (finiteMomentPotentialAt M 0).eval 0 :=
    (integral_finiteMomentMeasure_snd M fun k ↦ (finiteMomentPotentialAt M k).eval 0).trans
      (sum_eval_zero_eq_zero_term M (probWeight true M))
  rw [hA, hB] at h0
  exact probWeight_zero_ne M
    (mul_right_cancel₀ (finiteMomentPotentialAt_zero_eval_zero_pos M).ne' h0)

/-! ### 4. Main Counterexample and Covariance Corollary -/

private lemma integral_prod_one {𝒳 α E : Type*} [MeasurableSpace 𝒳] [CommMonoid E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure 𝒳) (Φ : 𝒳 → α → α → E) (f g : α) :
    (∫ ω, ∏ _j : Fin 1, Φ ω f g ∂μ) = ∫ ω, Φ ω f g ∂μ :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ Fin.prod_univ_one _)
private lemma integral_prod_two_real {𝒳 α : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    (Φ : 𝒳 → α → α → ℝ) (f g h k : α) :
    (∫ ω, ∏ j : Fin 2, Φ ω (![f, h] j) (![g, k] j) ∂μ) = ∫ ω, Φ ω f g * Φ ω h k ∂μ :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ Fin.prod_univ_two _)
private lemma integral_prod_two_cond {𝒳 α : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    (Φ : 𝒳 → α → α → ℂ) (f g h k : α) :
    (∫ ω, ∏ j : Fin 2, cond (![false, true] j) star id (Φ ω (![f, h] j) (![g, k] j)) ∂μ) =
      ∫ ω, Φ ω f g * star (Φ ω h k) ∂μ :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [Fin.prod_univ_two]; simp)
private lemma finiteMomentPot_real_single_eq {M : ℕ} (hM : 1 ≤ M)
    (f g : BoundaryTraceSpace (unitBallOpens 3)) :
    (∫ ω, (finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) f g ∂(finiteMomentMeasure M)) =
      ∫ ω, (finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) f g
        ∂(finiteMomentMeasure M) :=
  (integral_prod_one (finiteMomentMeasure M) (fun ω u v ↦ (finiteMomentPotA M ω).dnMap
    (isBounded_unitBallOpens 3) u v) f g).symm.trans
    ((finiteMomentPot_real_moments_eq M hM (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ g)).trans
      (integral_prod_one (finiteMomentMeasure M) (fun ω u v ↦ (finiteMomentPotB M ω).dnMap
        (isBounded_unitBallOpens 3) u v) f g))
private lemma finiteMomentPot_real_pair_eq {M : ℕ} (hM : 2 ≤ M)
    (f g h k : BoundaryTraceSpace (unitBallOpens 3)) :
    (∫ ω, (finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) f g *
        (finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) h k ∂(finiteMomentMeasure M)) =
      ∫ ω, (finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) f g *
        (finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) h k ∂(finiteMomentMeasure M) :=
  (integral_prod_two_real (finiteMomentMeasure M) (fun ω u v ↦ (finiteMomentPotA M ω).dnMap
    (isBounded_unitBallOpens 3) u v) f g h k).symm.trans
    ((finiteMomentPot_real_moments_eq M hM ![f, h] ![g, k]).trans
      (integral_prod_two_real (finiteMomentMeasure M) (fun ω u v ↦ (finiteMomentPotB M ω).dnMap
        (isBounded_unitBallOpens 3) u v) f g h k))
private lemma finiteMomentPot_complex_single_eq {M : ℕ} (hM : 1 ≤ M)
    (f g : ComplexBoundaryTraceSpace (unitBallOpens 3)) (flag : Bool) :
    (∫ ω, cond flag star id (sesquilinearPairing ((finiteMomentPotA M ω).dnMap
        (isBounded_unitBallOpens 3)) f g) ∂(finiteMomentMeasure M)) =
      ∫ ω, cond flag star id (sesquilinearPairing ((finiteMomentPotB M ω).dnMap
        (isBounded_unitBallOpens 3)) f g) ∂(finiteMomentMeasure M) :=
  (integral_prod_one (finiteMomentMeasure M) (fun ω u v ↦ cond flag star id
    (sesquilinearPairing ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) u v))
    f g).symm.trans
    ((finiteMomentPot_complex_moments_eq M hM (fun _ ↦ f) (fun _ ↦ g) (fun _ ↦ flag)).trans
      (integral_prod_one (finiteMomentMeasure M) (fun ω u v ↦ cond flag star id
        (sesquilinearPairing ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) u v))
        f g))
private lemma finiteMomentPot_complex_pair_eq {M : ℕ} (hM : 2 ≤ M)
    (f g h k : ComplexBoundaryTraceSpace (unitBallOpens 3)) :
    (∫ ω, sesquilinearPairing ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) f g *
        star (sesquilinearPairing ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) h k)
        ∂(finiteMomentMeasure M)) =
      ∫ ω, sesquilinearPairing ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) f g *
        star (sesquilinearPairing ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) h k)
        ∂(finiteMomentMeasure M) :=
  (integral_prod_two_cond (finiteMomentMeasure M) (fun ω u v ↦ sesquilinearPairing
    ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) u v) f g h k).symm.trans
    ((finiteMomentPot_complex_moments_eq M hM ![f, h] ![g, k] ![false, true]).trans
      (integral_prod_two_cond (finiteMomentMeasure M) (fun ω u v ↦ sesquilinearPairing
        ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) u v) f g h k))
private lemma integral_sub_mul_star_sub_eq {𝒳 𝕜 : Type*} [MeasurableSpace 𝒳] [Finite 𝒳]
    [MeasurableSingletonClass 𝒳] [RCLike 𝕜] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {a₁ a₂ b₁ b₂ : 𝒳 → 𝕜} {c₁ c₂ : 𝕜}
    (h12 : ∫ ω, a₁ ω * star (a₂ ω) ∂μ = ∫ ω, b₁ ω * star (b₂ ω) ∂μ)
    (h1 : ∫ ω, a₁ ω ∂μ = ∫ ω, b₁ ω ∂μ) (h2 : ∫ ω, star (a₂ ω) ∂μ = ∫ ω, star (b₂ ω) ∂μ) :
    ∫ ω, (a₁ ω - c₁) * star (a₂ ω - c₂) ∂μ = ∫ ω, (b₁ ω - c₁) * star (b₂ ω - c₂) ∂μ := by
  have expand (u₁ u₂ : 𝒳 → 𝕜) :
      ∫ ω, (u₁ ω - c₁) * star (u₂ ω - c₂) ∂μ =
        (∫ ω, u₁ ω * star (u₂ ω) ∂μ) - star c₂ * (∫ ω, u₁ ω ∂μ) -
          c₁ * (∫ ω, star (u₂ ω) ∂μ) + c₁ * star c₂ := by
    have hpt : (fun ω ↦ (u₁ ω - c₁) * star (u₂ ω - c₂)) =
        fun ω ↦ u₁ ω * star (u₂ ω) - star c₂ * u₁ ω - c₁ * star (u₂ ω) + c₁ * star c₂ :=
      funext fun _ ↦ by rw [star_sub]; ring
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [expand a₁ a₂, expand b₁ b₂, h12, h1, h2]

/-- The expected DN maps of `finiteMomentPotA M` and `finiteMomentPotB M` agree whenever
$1 \le M$. -/
theorem weakOpExpectation_finiteMomentPot_eq {M : ℕ} (hM : 1 ≤ M) :
    weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M) =
      weakOpExpectation (hasWeakOpExpectation_finiteMomentPotB M) :=
  ContinuousLinearMap.ext fun f ↦ ContinuousLinearMap.ext fun g ↦
    (weakOpExpectation_apply (hasWeakOpExpectation_finiteMomentPotA M) f g).trans
      ((finiteMomentPot_real_single_eq hM f g).trans
        (weakOpExpectation_apply (hasWeakOpExpectation_finiteMomentPotB M) f g).symm)
private lemma weakOpExp_apply_eq {M : ℕ} (hM : 1 ≤ M)
    (f g : BoundaryTraceSpace (unitBallOpens 3)) :
    weakOpExpectation (hasWeakOpExpectation_finiteMomentPotB M) f g =
      weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M) f g :=
  (congrArg (fun T : BoundaryTraceSpace (unitBallOpens 3) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens 3)) ↦ T f g)
    (weakOpExpectation_finiteMomentPot_eq hM)).symm
private lemma sesq_weakOpExp_apply_eq {M : ℕ} (hM : 1 ≤ M)
    (f g : ComplexBoundaryTraceSpace (unitBallOpens 3)) :
    sesquilinearPairing (weakOpExpectation (hasWeakOpExpectation_finiteMomentPotB M)) f g =
      sesquilinearPairing (weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M)) f g :=
  (congrArg (fun T : BoundaryTraceSpace (unitBallOpens 3) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens 3)) ↦ sesquilinearPairing T f g)
    (weakOpExpectation_finiteMomentPot_eq hM)).symm

/-- For $M \ge 2$, the real DN covariance forms of `finiteMomentPotA M` and `finiteMomentPotB M`
are equal everywhere. -/
theorem dnCovarianceReal_finiteMomentPot_eq {M : ℕ} (hM : 2 ≤ M) :
    dnCovarianceReal (finiteMomentMeasure M) (hasWeakOpExpectation_finiteMomentPotA M) =
      dnCovarianceReal (finiteMomentMeasure M) (hasWeakOpExpectation_finiteMomentPotB M) := by
  funext f g h k
  let e₁ := weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M) f g
  let e₂ := weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M) h k
  have hA : dnCovarianceReal (finiteMomentMeasure M)
        (hasWeakOpExpectation_finiteMomentPotA M) f g h k =
      ∫ ω, ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) f g - e₁) *
        star ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) h k - e₂)
        ∂(finiteMomentMeasure M) := by simp only [star_trivial]; rfl
  have hB : dnCovarianceReal (finiteMomentMeasure M)
        (hasWeakOpExpectation_finiteMomentPotB M) f g h k =
      ∫ ω, ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) f g - e₁) *
        star ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) h k - e₂)
        ∂(finiteMomentMeasure M) :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [star_trivial]
      exact congrArg₂ (· * ·)
        (congrArg ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) f g - ·)
          (weakOpExp_apply_eq (by omega) f g))
        (congrArg ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) h k - ·)
          (weakOpExp_apply_eq (by omega) h k)))
  have h12 : (∫ ω, (finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) f g *
        star ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) h k)
        ∂(finiteMomentMeasure M)) =
      ∫ ω, (finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) f g *
        star ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) h k)
        ∂(finiteMomentMeasure M) := by
    simpa only [star_trivial] using finiteMomentPot_real_pair_eq hM f g h k
  have h2 : (∫ ω, star ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3) h k)
        ∂(finiteMomentMeasure M)) =
      ∫ ω, star ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3) h k)
        ∂(finiteMomentMeasure M) := by
    simpa only [star_trivial] using finiteMomentPot_real_single_eq (by omega) h k
  exact hA.trans ((integral_sub_mul_star_sub_eq h12
    (finiteMomentPot_real_single_eq (by omega) f g) h2).trans hB.symm)

/-- For $M \ge 2$, the complex sesquilinear DN covariance forms of `finiteMomentPotA M` and
`finiteMomentPotB M` are equal everywhere. -/
theorem dnCovarianceComplex_finiteMomentPot_eq {M : ℕ} (hM : 2 ≤ M) :
    dnCovarianceComplex (finiteMomentMeasure M) (hasWeakOpExpectation_finiteMomentPotA M) =
      dnCovarianceComplex (finiteMomentMeasure M) (hasWeakOpExpectation_finiteMomentPotB M) := by
  funext f g h k
  let c₁ := sesquilinearPairing (weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M)) f g
  let c₂ := sesquilinearPairing (weakOpExpectation (hasWeakOpExpectation_finiteMomentPotA M)) h k
  have hA : dnCovarianceComplex (finiteMomentMeasure M)
        (hasWeakOpExpectation_finiteMomentPotA M) f g h k =
      ∫ ω, (sesquilinearPairing ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) f g -
          c₁) *
        star (sesquilinearPairing ((finiteMomentPotA M ω).dnMap (isBounded_unitBallOpens 3)) h k -
          c₂) ∂(finiteMomentMeasure M) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg₂ (· * star ·)
      (sesquilinearPairing_sub_op _ _ f g) (sesquilinearPairing_sub_op _ _ h k))
  have hB : dnCovarianceComplex (finiteMomentMeasure M)
        (hasWeakOpExpectation_finiteMomentPotB M) f g h k =
      ∫ ω, (sesquilinearPairing ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) f g -
          c₁) *
        star (sesquilinearPairing ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) h k -
          c₂) ∂(finiteMomentMeasure M) :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ congrArg₂ (· * star ·)
      ((sesquilinearPairing_sub_op _ _ f g).trans (congrArg (sesquilinearPairing
        ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) f g - ·)
        (sesq_weakOpExp_apply_eq (by omega) f g)))
      ((sesquilinearPairing_sub_op _ _ h k).trans (congrArg (sesquilinearPairing
        ((finiteMomentPotB M ω).dnMap (isBounded_unitBallOpens 3)) h k - ·)
        (sesq_weakOpExp_apply_eq (by omega) h k))))
  have h1 := finiteMomentPot_complex_single_eq (by omega : 1 ≤ M) f g false
  have h2 := finiteMomentPot_complex_single_eq (by omega : 1 ≤ M) h k true
  simp only [Bool.cond_false, Bool.cond_true, id_eq] at h1 h2
  exact hA.trans ((integral_sub_mul_star_sub_eq
    (finiteMomentPot_complex_pair_eq hM f g h k) h1 h2).trans hB.symm)

/-- **Non-uniqueness from finite DN moment hierarchies**:
for every $M \ge 1$, there exist finitely supported random nonnegative real-analytic radial
potentials $q_A, q_B$ on $B(0, 1) \subset \mathbb{R}^3$ matching in all real bilinear and complex
sesquilinear DN moments (with arbitrary conjugation flags) of order $1 \le r \le M$, with all
moment products integrable and $\mathbb{E} q_A \ne \mathbb{E} q_B$. -/
theorem finite_dn_moments_counterexample {M : ℕ} (hM : 1 ≤ M) :
    ∃ (𝒳 : Type) (_ : MeasurableSpace 𝒳) (μ : Measure 𝒳) (_ : IsProbabilityMeasure μ)
      (qA qB : 𝒳 → SmoothNonnegPotential (unitBallOpens 3))
      (hqA : IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) μ qA)
      (hqB : IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) μ qB)
      (hExpA : HasWeakOpExpectation μ (fun ω ↦ (qA ω).dnMap (isBounded_unitBallOpens 3)))
      (hExpB : HasWeakOpExpectation μ (fun ω ↦ (qB ω).dnMap (isBounded_unitBallOpens 3))),
      (Set.range qA).Finite ∧ (Set.range qB).Finite ∧
      (∀ ω : 𝒳, ∃ R : ℝ, 1 < R ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
        (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x‖ = ‖y‖ → g x = g y) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (qA ω).eval x = g x)) ∧
      (∀ ω : 𝒳, ∃ R : ℝ, 1 < R ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
        (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x‖ = ‖y‖ → g x = g y) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (qB ω).eval x = g x)) ∧
      (∀ (r : ℕ) (f g : Fin r → BoundaryTraceSpace (unitBallOpens 3)),
        Integrable (fun ω ↦ ∏ j : Fin r, (qA ω).dnMap (isBounded_unitBallOpens 3) (f j) (g j))
            μ ∧
        Integrable (fun ω ↦ ∏ j : Fin r, (qB ω).dnMap (isBounded_unitBallOpens 3) (f j) (g j))
            μ) ∧
      (∀ (r : ℕ) (f g : Fin r → ComplexBoundaryTraceSpace (unitBallOpens 3))
        (conjFlag : Fin r → Bool),
        Integrable (fun ω ↦ ∏ j : Fin r, cond (conjFlag j) star id
          (sesquilinearPairing ((qA ω).dnMap (isBounded_unitBallOpens 3)) (f j) (g j))) μ ∧
        Integrable (fun ω ↦ ∏ j : Fin r, cond (conjFlag j) star id
          (sesquilinearPairing ((qB ω).dnMap (isBounded_unitBallOpens 3)) (f j) (g j))) μ) ∧
      weakOpExpectation hExpA = weakOpExpectation hExpB ∧
      (∀ (r : ℕ), 1 ≤ r → r ≤ M → ∀ (f g : Fin r → BoundaryTraceSpace (unitBallOpens 3)),
        (∫ ω, ∏ j : Fin r, (qA ω).dnMap (isBounded_unitBallOpens 3) (f j) (g j) ∂μ) =
          ∫ ω, ∏ j : Fin r, (qB ω).dnMap (isBounded_unitBallOpens 3) (f j) (g j) ∂μ) ∧
      (∀ (r : ℕ), 1 ≤ r → r ≤ M →
        ∀ (f g : Fin r → ComplexBoundaryTraceSpace (unitBallOpens 3)) (conjFlag : Fin r → Bool),
        (∫ ω, ∏ j : Fin r, cond (conjFlag j) star id
          (sesquilinearPairing ((qA ω).dnMap (isBounded_unitBallOpens 3)) (f j) (g j)) ∂μ) =
          ∫ ω, ∏ j : Fin r, cond (conjFlag j) star id
            (sesquilinearPairing ((qB ω).dnMap (isBounded_unitBallOpens 3)) (f j) (g j)) ∂μ) ∧
      meanSmoothNonnegPotential (isBounded_unitBallOpens 3) hqA ≠
        meanSmoothNonnegPotential (isBounded_unitBallOpens 3) hqB :=
  ⟨Fin (M + 2) × Fin (M + 2), inferInstance, finiteMomentMeasure M, inferInstance,
    finiteMomentPotA M, finiteMomentPotB M, isUniformlyCNBoundedPotential_finiteMomentPotA M,
    isUniformlyCNBoundedPotential_finiteMomentPotB M, hasWeakOpExpectation_finiteMomentPotA M,
    hasWeakOpExpectation_finiteMomentPotB M, Set.finite_range _, Set.finite_range _,
    finiteMomentPotA_analytic M, finiteMomentPotB_analytic M,
    fun _ _ _ ↦ ⟨Integrable.of_finite, Integrable.of_finite⟩,
    fun _ _ _ _ ↦ ⟨Integrable.of_finite, Integrable.of_finite⟩,
    weakOpExpectation_finiteMomentPot_eq hM,
    fun _ _ hr f g ↦ finiteMomentPot_real_moments_eq M hr f g,
    fun _ _ hr f g conjFlag ↦ finiteMomentPot_complex_moments_eq M hr f g conjFlag,
    meanSmoothNonnegPotential_finiteMomentPot_ne M⟩

/-- **Expected DN map and covariance do not determine $\mathbb{E} q$**: specializing the finite
moment construction to $M = 2$ yields finitely supported random real-analytic radial potentials
$q_A, q_B$ with matching weak operator expectation and matching real and complex DN covariance
forms, yet $\mathbb{E} q_A \ne \mathbb{E} q_B$. -/
theorem dnCovariance_eq_ne_mean_exists :
    ∃ (𝒳 : Type) (_ : MeasurableSpace 𝒳) (μ : Measure 𝒳) (_ : IsProbabilityMeasure μ)
      (qA qB : 𝒳 → SmoothNonnegPotential (unitBallOpens 3))
      (hqA : IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) μ qA)
      (hqB : IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) μ qB)
      (hExpA : HasWeakOpExpectation μ (fun ω ↦ (qA ω).dnMap (isBounded_unitBallOpens 3)))
      (hExpB : HasWeakOpExpectation μ (fun ω ↦ (qB ω).dnMap (isBounded_unitBallOpens 3))),
      (Set.range qA).Finite ∧ (Set.range qB).Finite ∧
      (∀ ω : 𝒳, ∃ R : ℝ, 1 < R ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
        (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x‖ = ‖y‖ → g x = g y) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (qA ω).eval x = g x)) ∧
      (∀ ω : 𝒳, ∃ R : ℝ, 1 < R ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        AnalyticOnNhd ℝ g (ball 0 R) ∧ (∀ x ∈ ball 0 R, 0 ≤ g x) ∧
        (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x‖ = ‖y‖ → g x = g y) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (qB ω).eval x = g x)) ∧
      weakOpExpectation hExpA = weakOpExpectation hExpB ∧
      dnCovarianceReal μ hExpA = dnCovarianceReal μ hExpB ∧
      dnCovarianceComplex μ hExpA = dnCovarianceComplex μ hExpB ∧
      meanSmoothNonnegPotential (isBounded_unitBallOpens 3) hqA ≠
        meanSmoothNonnegPotential (isBounded_unitBallOpens 3) hqB :=
  ⟨Fin 4 × Fin 4, inferInstance, finiteMomentMeasure 2, inferInstance,
    finiteMomentPotA 2, finiteMomentPotB 2, isUniformlyCNBoundedPotential_finiteMomentPotA 2,
    isUniformlyCNBoundedPotential_finiteMomentPotB 2, hasWeakOpExpectation_finiteMomentPotA 2,
    hasWeakOpExpectation_finiteMomentPotB 2, Set.finite_range _, Set.finite_range _,
    finiteMomentPotA_analytic 2, finiteMomentPotB_analytic 2,
    weakOpExpectation_finiteMomentPot_eq (by omega : 1 ≤ 2),
    dnCovarianceReal_finiteMomentPot_eq (le_rfl : 2 ≤ 2),
    dnCovarianceComplex_finiteMomentPot_eq (le_rfl : 2 ≤ 2),
    meanSmoothNonnegPotential_finiteMomentPot_ne 2⟩

end Papers.arxiv_2605_20004
end
