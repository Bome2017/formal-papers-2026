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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2607_16914.EntropyRate
public import Papers.arxiv_2607_16914.VariationalBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Convexification of Relative Entropy Rate and Variational MSE Bounds

This module formalizes Sections 3.3.2–3.3.3 of Trevor N. Wolf and Jay W. McMahon,
*Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under Distribution
Ambiguity* (`arXiv:2607.16914v1`), under standard Lean axioms.

## Main declarations

* `frobNorm`, `traceMulCLM`: diamond-free Frobenius matrix norm and trace pairing functional.
* `klRateGrad`, `hasFDerivAt_klRateGaussianClosedForm`, `convexOn_klRateGaussianClosedForm`,
  `klRateLinearizedStep`: Fréchet derivative, convexity on symmetric matrices, and first-order
  Euler linearization of the closed-form Gaussian relative entropy rate bound (`eqn:const_3`).
* `mseUpperBoundDerivLam`, `mseUpperBoundGradP`, `mseUpperBoundDerivR`,
  `hasDerivAt_mseUpperBound_lam`, `hasFDerivAt_mseUpperBound_P`, `hasDerivAt_mseUpperBound_R`,
  `mseLinearizedEq`: partial derivatives and linearization of the variational MSE upper bound
  (`eqn:MSE_upper_bound`, `eqn:const_4`).
* `mseStationarity`, `strictConvexOn_mseUpperBound`, `convexOn_mseUpperBound`,
  `isMinOn_mseUpperBound_of_mseStationarity_eq_zero`: first-order optimality function
  `\psi_k` (`eqn:FON_cond`), strict convexity of `mseUpperBound P R` on the positive-definite
  pencil domain, and global optimality of stationary points.
* `mseStationarityDerivLam`, `mseStationarityGradP`, `mseStationarityDerivR`,
  `hasDerivAt_mseStationarity_lam`, `hasFDerivAt_mseStationarity_P`,
  `hasDerivAt_mseStationarity_R`, `mseStationarityLinearizedEq`: exact partial derivatives and
  linearization of `\psi_k` (`eqn:const_5`).

## Source correspondence

* Relative entropy rate bound and linearization (`eqn:entropy_rate_ub_new`, `eqn:const_3`):
  `methods.tex`, Section 3.3.2, lines 491–522.
* Variational MSE upper bound linearization (`eqn:MSE_upper_bound`, `eqn:const_4`):
  `methods.tex`, Section 3.3.3, lines 526–563.
* First-order optimality condition and linearization (`eqn:FON_cond`, `eqn:const_5`):
  `methods.tex`, Section 3.3.3, lines 565–602.

## Formalization Notes

In `methods.tex` (`arXiv:2607.16914v1`), Section 3.3.3:
* In the displayed derivative `\overline{\partial \psi_k / \partial \lambda_k}` following
  `eqn:const_5` (lines 587–589), the third term prints
  `-\mathrm{tr}[(I - \bar{\lambda}_k \bar{P}_k)^{-1} \bar{P}_k]` with `\bar{\lambda}_k` in
  place of `2\bar{\lambda}_k` (and writes `2\lambda_k` instead of `2\bar{\lambda}_k` in the
  second term). With the missing factor of `2`, the first and third trace terms cancel, giving
  `2\bar{\lambda}_k \mathrm{tr}[(I - 2\bar{\lambda}_k \bar{P}_k)^{-2} \bar{P}_k^2]`.
  `mseStationarityDerivLam` and `hasDerivAt_mseStationarity_lam` formalize this exact derivative.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped Topology ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.Operator RightActions

namespace Papers.arxiv_2607_16914

/-! ### Section 1: Diamond-Free Frobenius Norm, Trace Functional, and Matrix Derivatives -/

/-- Frobenius norm `√((Aᵀ * A).trace)` of a real square matrix, defined directly without norm
typeclass diamonds against the operator norm. -/
noncomputable def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := √((Aᵀ * A).trace)

theorem frobNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm A = √((Aᵀ * A).trace) := rfl

private lemma trace_transpose_mul_self_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ * A).trace = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise sum-of-squares formula for `frobNorm A`. -/
theorem frobNorm_eq_sqrt_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm A = √(∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) := by
  rw [frobNorm_def, trace_transpose_mul_self_eq_sum_sq]

/-- Nonnegativity of `frobNorm A`. -/
theorem frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

@[simp]
theorem frobNorm_zero (n : ℕ) : frobNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [frobNorm_def]

/-- Positive homogeneity of `frobNorm` under scalar multiplication. -/
theorem frobNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNorm_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    show c * (c * (Aᵀ * A).trace) = c ^ 2 * (Aᵀ * A).trace by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let toEuclid : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun M ↦ (WithLp.equiv 2 (Fin n × Fin n → ℝ)).symm (fun p ↦ M p.1 p.2)
  have hnorm : ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖toEuclid M‖ = frobNorm M := fun M ↦ by
    rw [PiLp.norm_eq_of_L2, frobNorm_eq_sqrt_sum_sq]; congr 1; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [toEuclid]
  rw [← hnorm (A + B), ← hnorm A, ← hnorm B]; exact norm_add_le (toEuclid A) (toEuclid B)

/-- Triangle inequality in difference form for `frobNorm`. -/
theorem frobNorm_sub_le {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  rw [show A - C = (A - B) + (B - C) by abel]; exact frobNorm_add_le (A - B) (B - C)

private lemma matrix_affine_sub {n : ℕ} (Pbar P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    (a • P₁ + b • P₂) - Pbar = a • (P₁ - Pbar) + b • (P₂ - Pbar) := by
  calc (a • P₁ + b • P₂) - Pbar = (a • P₁ + b • P₂) - (a + b) • Pbar := by rw [hab, one_smul]
    _ = a • (P₁ - Pbar) + b • (P₂ - Pbar) := by simp only [add_smul, smul_sub]; abel

private lemma real_affine_sub (xbar x₁ x₂ : ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a * x₁ + b * x₂) - xbar = a * (x₁ - xbar) + b * (x₂ - xbar) := by
  calc (a * x₁ + b * x₂) - xbar = (a * x₁ + b * x₂) - (a + b) * xbar := by rw [hab, one_mul]
    _ = a * (x₁ - xbar) + b * (x₂ - xbar) := by ring

private lemma real_affine_const (c : ℝ) {a b : ℝ} (hab : a + b = 1) : c = a * c + b * c := by
  calc c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := by ring

private lemma convexComb_le (a b x₁ x₂ M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ M) (h₂ : x₂ ≤ M) : a * x₁ + b * x₂ ≤ M := by
  calc a * x₁ + b * x₂ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

private lemma frobNorm_affine_sub_le {n : ℕ} (Pbar P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    frobNorm ((a • P₁ + b • P₂) - Pbar) ≤ a * frobNorm (P₁ - Pbar) + b * frobNorm (P₂ - Pbar) := by
  rw [matrix_affine_sub Pbar P₁ P₂ hab]
  have htri := frobNorm_add_le (a • (P₁ - Pbar)) (b • (P₂ - Pbar))
  rwa [frobNorm_smul, frobNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri

private lemma abs_affine_sub_le (xbar x₁ x₂ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : |(a * x₁ + b * x₂) - xbar| ≤ a * |x₁ - xbar| + b * |x₂ - xbar| := by
  rw [real_affine_sub xbar x₁ x₂ hab]
  have htri := abs_add_le (a * (x₁ - xbar)) (b * (x₂ - xbar))
  rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri

/-- Continuous linear functional `dP ↦ (G * dP).trace` on `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def traceMulCLM {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  { toFun := fun dP ↦ (G * dP).trace
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c X ↦ by
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    cont := (continuous_id.matrix_trace).comp (continuous_const.matrix_mul continuous_id) }

@[simp, grind =]
theorem traceMulCLM_apply {n : ℕ} (G dP : Matrix (Fin n) (Fin n) ℝ) :
    traceMulCLM G dP = (G * dP).trace := rfl

private noncomputable def traceNormedCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

private lemma hasFDerivAt_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : E → Matrix (Fin n) (Fin n) ℝ} {f' : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (f y).trace) ((traceNormedCLM n).comp f') x :=
  ((traceNormedCLM n).hasFDerivAt.comp x hf).congr_fderiv (by ext v; rfl)

private lemma hasDerivAt_trace {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y).trace) f'.trace x :=
  ((traceNormedCLM n).hasFDerivAt.comp_hasDerivAt x hf).congr_deriv rfl

private lemma hasFDerivAt_log_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Real.log M.det) (traceMulCLM A⁻¹) A := by
  refine ((Real.hasDerivAt_log hA).comp_hasFDerivAt A
    (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hA))).congr_fderiv ?_
  ext dM; change A.det⁻¹ * (A.det * (A⁻¹ * dM).trace) = (A⁻¹ * dM).trace
  rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]

private lemma hasFDerivAt_matrix_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hA)
  have hu' : ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) = A⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu', hu] at h; simpa only [Matrix.nonsing_inv_eq_ringInverse] using h

private lemma hasFDerivAt_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f g : E → Matrix (Fin n) (Fin n) ℝ} {f' g' : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).isBoundedBilinearMap.deriv
        (f x, g x)).comp (f'.prod g')) x :=
  (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).isBoundedBilinearMap.hasFDerivAt
    (p := (f x, g x))).comp x (hf.prodMk hg)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_one_sub_two_smul {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) :
    HasDerivAt (fun lam : ℝ ↦ 1 - (2 * lam) • Pbar) (-((2 : ℝ) • Pbar)) lamBar :=
  ((hasDerivAt_const lamBar (1 : Matrix (Fin n) (Fin n) ℝ)).sub
    (((hasDerivAt_id' lamBar).const_mul (2 : ℝ)).smul_const Pbar)).congr_deriv (by simp)

private lemma hasFDerivAt_one_sub_two_smul {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) :
    HasFDerivAt (fun P : Matrix (Fin n) (Fin n) ℝ ↦ 1 - (2 * lamBar) • P)
      ((-(2 * lamBar)) • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) Pbar :=
  ((hasFDerivAt_const (1 : Matrix (Fin n) (Fin n) ℝ) Pbar).sub
    ((hasFDerivAt_id Pbar).const_smul (2 * lamBar))).congr_fderiv
    ((zero_sub ((2 * lamBar) • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))).trans
      (neg_smul (2 * lamBar) (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))).symm)

private lemma inv_one_sub_smul_comm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hdet : (1 - c • P).det ≠ 0) : (1 - c • P)⁻¹ * P = P * (1 - c • P)⁻¹ := by
  let _ := ((Matrix.isUnit_iff_isUnit_det (1 - c • P)).2 (isUnit_iff_ne_zero.mpr hdet)).invertible
  have hcomm : (1 - c • P) * P = P * (1 - c • P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  calc (1 - c • P)⁻¹ * P = (1 - c • P)⁻¹ * (P * (1 - c • P)) * (1 - c • P)⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = (1 - c • P)⁻¹ * ((1 - c • P) * P) * (1 - c • P)⁻¹ := by rw [hcomm]
    _ = P * (1 - c • P)⁻¹ := by
        simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]

private lemma isHermitian_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 2: Convexification of Relative Entropy Rate Constraints -/

/-- Matrix gradient `\overline{\nabla_P \dot{R}^{\mathrm{ub}}}` of the closed-form Gaussian
relative entropy rate bound with respect to `P` evaluated at `Pbar`. -/
noncomputable def klRateGrad {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (Pbar : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / (4 * σ ^ 2)) • ∑ i : Fin n, ((H i * Pbar).trace • H i + (2 : ℝ) • (H i * Pbar * H i))

theorem klRateGrad_def {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (Pbar : Matrix (Fin n) (Fin n) ℝ) :
    klRateGrad σ H Pbar = (1 / (4 * σ ^ 2)) •
      ∑ i : Fin n, ((H i * Pbar).trace • H i + (2 : ℝ) • (H i * Pbar * H i)) := rfl

/-- Symmetry (Hermitianness) of `klRateGrad σ H Pbar` when `Pbar` and every `H i` are
Hermitian. -/
theorem isHermitian_klRateGrad {n : ℕ} (σ : ℝ)
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i : Fin n, (H i).IsHermitian)
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hP : Pbar.IsHermitian) :
    (klRateGrad σ H Pbar).IsHermitian := by
  rw [klRateGrad_def]
  refine Matrix.IsHermitian.smul (isHermitian_finset_sum Finset.univ _ fun i _ ↦ ?_)
    (by simp [IsSelfAdjoint])
  refine ((hH i).smul (by simp [IsSelfAdjoint])).add
    (Matrix.IsHermitian.smul ?_ (by simp [IsSelfAdjoint]))
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (hH i).eq, hP.eq, Matrix.mul_assoc]

private lemma klRateGaussianClosedForm_eq {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    klRateGaussianClosedForm σ H P =
      (1 / (8 * σ ^ 2)) * ∑ i : Fin n, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace) := rfl

private lemma hasFDerivAt_sum_traceMulCLM {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ → ℝ) (G : ι → Matrix (Fin n) (Fin n) ℝ)
    (Pbar : Matrix (Fin n) (Fin n) ℝ)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (traceMulCLM (G i)) Pbar) :
    HasFDerivAt (fun P ↦ ∑ i ∈ s, f i P) (traceMulCLM (∑ i ∈ s, G i)) Pbar := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (hasFDerivAt_const (0 : ℝ) Pbar).congr_fderiv
      (ContinuousLinearMap.ext fun dP ↦ by simp)
  | @insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun P ↦ by
      simp [Finset.sum_insert ha])).congr_fderiv ?_
    ext dP
    rw [Finset.sum_insert ha]
    change (G a * dP).trace + ((∑ i ∈ s, G i) * dP).trace = ((G a + ∑ i ∈ s, G i) * dP).trace
    rw [Matrix.add_mul, Matrix.trace_add]

/-- Exact Fréchet derivative of `P ↦ klRateGaussianClosedForm σ H P` at `Pbar`:
`dP ↦ (klRateGrad σ H Pbar * dP).trace`. -/
theorem hasFDerivAt_klRateGaussianClosedForm {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (Pbar : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (klRateGaussianClosedForm σ H) (traceMulCLM (klRateGrad σ H Pbar)) Pbar := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun P : Matrix (Fin n) (Fin n) ℝ ↦
        (H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)
        (traceMulCLM ((2 * (H i * Pbar).trace) • H i + (4 : ℝ) • (H i * Pbar * H i))) Pbar := by
    intro i; let L := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (H i)
    have hmul := hasFDerivAt_matMul (L.hasFDerivAt (x := Pbar)) (L.hasFDerivAt (x := Pbar))
    have htr_sq := (hasFDerivAt_trace hmul).congr_of_eventuallyEq
      (f₁ := fun P : Matrix (Fin n) (Fin n) ℝ ↦ ((H i * P) ^ 2).trace)
      (Filter.Eventually.of_forall fun P ↦ by
        change ((H i * P) ^ 2).trace = (H i * P * (H i * P)).trace; rw [sq])
    refine ((hasFDerivAt_trace (L.hasFDerivAt (x := Pbar))).pow 2 |>.add
      (htr_sq.const_mul (2 : ℝ))).congr_fderiv ?_; ext dP
    change ((2 : ℕ) • (H i * Pbar).trace ^ (2 - 1)) * (H i * dP).trace +
        2 * ((H i * Pbar) * (H i * dP) + (H i * dP) * (H i * Pbar)).trace =
      (((2 * (H i * Pbar).trace) • H i + (4 : ℝ) • (H i * Pbar * H i)) * dP).trace
    have hcomm : (H i * dP * (H i * Pbar)).trace = (H i * Pbar * H i * dP).trace := by
      rw [Matrix.trace_mul_comm (H i * dP) (H i * Pbar)]
      simp only [Matrix.mul_assoc]
    simp only [Matrix.trace_add, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, nsmul_eq_mul]
    rw [← Matrix.mul_assoc (H i * Pbar) (H i) dP, hcomm]
    simp only [Matrix.mul_assoc]
    norm_num
    ring
  have hsum0 := hasFDerivAt_sum_traceMulCLM Finset.univ
    (fun i (P : Matrix (Fin n) (Fin n) ℝ) ↦ (H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)
    (fun i : Fin n ↦ (2 * (H i * Pbar).trace) • H i + (4 : ℝ) • (H i * Pbar * H i))
    Pbar fun i _ ↦ hterm i
  have hsum : HasFDerivAt (fun P : Matrix (Fin n) (Fin n) ℝ ↦
      (1 / (8 * σ ^ 2)) * ∑ i : Fin n, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace))
      ((1 / (8 * σ ^ 2)) • traceMulCLM
        (∑ i : Fin n, ((2 * (H i * Pbar).trace) • H i + (4 : ℝ) • (H i * Pbar * H i)))) Pbar :=
    hsum0.const_smul (1 / (8 * σ ^ 2))
  have hfn : (fun P : Matrix (Fin n) (Fin n) ℝ ↦
      (1 / (8 * σ ^ 2)) * ∑ i : Fin n, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)) =
      klRateGaussianClosedForm σ H := by ext P; exact (klRateGaussianClosedForm_eq σ H P).symm
  rw [hfn] at hsum; refine hsum.congr_fderiv ?_; ext dP
  change (1 / (8 * σ ^ 2)) * ((∑ i : Fin n,
      ((2 * (H i * Pbar).trace) • H i + (4 : ℝ) • (H i * Pbar * H i))) * dP).trace =
    (klRateGrad σ H Pbar * dP).trace
  rw [klRateGrad_def, Matrix.smul_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Hermitian transpose form of `hasFDerivAt_klRateGaussianClosedForm`: when `Pbar` and every
`H i` are Hermitian, the Fréchet derivative equals `dP ↦ ((klRateGrad σ H Pbar)ᵀ * dP).trace`. -/
theorem hasFDerivAt_klRateGaussianClosedForm_of_isHermitian {n : ℕ} (σ : ℝ)
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i : Fin n, (H i).IsHermitian)
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hP : Pbar.IsHermitian) :
    HasFDerivAt (klRateGaussianClosedForm σ H) (traceMulCLM (klRateGrad σ H Pbar)ᵀ) Pbar := by
  have hsymm : (klRateGrad σ H Pbar)ᵀ = klRateGrad σ H Pbar := by
    have hh := isHermitian_klRateGrad σ hH hP
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [hsymm]; exact hasFDerivAt_klRateGaussianClosedForm σ H Pbar

/-- Convexity of `P ↦ klRateGaussianClosedForm σ H P` on the subspace of Hermitian matrices
whenever each `H i` is positive semidefinite (when `H i` is indefinite, as in three-body
gravitational Hessians, `klRateGaussianClosedForm` is generally nonconvex in `P`, motivating
the first-order linearization `klRateLinearizedStep`). -/
theorem convexOn_klRateGaussianClosedForm {n : ℕ} (σ : ℝ)
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i : Fin n, (H i).PosSemidef) :
    ConvexOn ℝ {P : Matrix (Fin n) (Fin n) ℝ | P.IsHermitian} (klRateGaussianClosedForm σ H) := by
  refine ⟨fun P₁ hP₁ P₂ hP₂ a b _ _ _ ↦
    (hP₁.smul (by simp [IsSelfAdjoint])).add (hP₂.smul (by simp [IsSelfAdjoint])),
    fun P₁ hP₁ P₂ hP₂ a b ha hb hab ↦ ?_⟩
  simp only [klRateGaussianClosedForm_eq, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrhs : a * ((1 / (8 * σ ^ 2)) * ((H i * P₁).trace ^ 2 + 2 * ((H i * P₁) ^ 2).trace)) +
      b * ((1 / (8 * σ ^ 2)) * ((H i * P₂).trace ^ 2 + 2 * ((H i * P₂) ^ 2).trace)) =
      (1 / (8 * σ ^ 2)) * (a * ((H i * P₁).trace ^ 2 + 2 * ((H i * P₁) ^ 2).trace) +
        b * ((H i * P₂).trace ^ 2 + 2 * ((H i * P₂) ^ 2).trace)) := by ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htr_lin : (H i * (a • P₁ + b • P₂)).trace =
      a * (H i * P₁).trace + b * (H i * P₂).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hsq1 : (H i * (a • P₁ + b • P₂)).trace ^ 2 ≤
      a * (H i * P₁).trace ^ 2 + b * (H i * P₂).trace ^ 2 := by
    rw [htr_lin]; simpa only [smul_eq_mul] using (Even.convexOn_pow (by decide : Even 2)).2
      (Set.mem_univ (H i * P₁).trace) (Set.mem_univ (H i * P₂).trace) ha hb hab
  have hquad_nonneg : 0 ≤ ((H i * (P₁ - P₂)) ^ 2).trace := by
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (H i)
    have hS_sq : S * S = H i := CFC.sqrt_mul_sqrt_self (H i) (hH i).nonneg
    have hS_herm : S.IsHermitian := by simpa using (CFC.sqrt_nonneg (H i)).isHermitian
    have hT : (S * (P₁ - P₂) * S)ᵀ = S * (P₁ - P₂) * S := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hS_herm.eq,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, (hP₁.sub hP₂).eq, Matrix.mul_assoc]
    have heq : ((H i * (P₁ - P₂)) ^ 2).trace =
        ((S * (P₁ - P₂) * S)ᵀ * (S * (P₁ - P₂) * S)).trace := by
      rw [hT, ← hS_sq, sq]
      calc (S * S * (P₁ - P₂) * (S * S * (P₁ - P₂))).trace
          = (S * (S * (P₁ - P₂) * S) * (S * (P₁ - P₂))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((S * (P₁ - P₂)) * (S * (S * (P₁ - P₂) * S))).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((S * (P₁ - P₂) * S) * (S * (P₁ - P₂) * S)).trace := by
              simp only [Matrix.mul_assoc]
    rw [heq, trace_transpose_mul_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq2_id : a * ((H i * P₁) ^ 2).trace + b * ((H i * P₂) ^ 2).trace -
      ((H i * (a • P₁ + b • P₂)) ^ 2).trace = a * b * ((H i * (P₁ - P₂)) ^ 2).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub]
    simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (H i * P₂) (H i * P₁)]
    calc a * (H i * P₁ * (H i * P₁)).trace + b * (H i * P₂ * (H i * P₂)).trace -
          (a * (a * (H i * P₁ * (H i * P₁)).trace + b * (H i * P₁ * (H i * P₂)).trace) +
            b * (a * (H i * P₁ * (H i * P₂)).trace + b * (H i * P₂ * (H i * P₂)).trace))
        = (a + b) * (a * (H i * P₁ * (H i * P₁)).trace + b * (H i * P₂ * (H i * P₂)).trace) -
          (a * (a * (H i * P₁ * (H i * P₁)).trace + b * (H i * P₁ * (H i * P₂)).trace) +
            b * (a * (H i * P₁ * (H i * P₂)).trace + b * (H i * P₂ * (H i * P₂)).trace)) := by
            rw [hab, one_mul]
      _ = a * b * ((H i * P₁ * (H i * P₁)).trace - (H i * P₁ * (H i * P₂)).trace -
            ((H i * P₁ * (H i * P₂)).trace - (H i * P₂ * (H i * P₂)).trace)) := by ring
  have hsq2 : ((H i * (a • P₁ + b • P₂)) ^ 2).trace ≤
      a * ((H i * P₁) ^ 2).trace + b * ((H i * P₂) ^ 2).trace := by
    have hnonneg := mul_nonneg (mul_nonneg ha hb) hquad_nonneg; linarith
  linarith

/-- First-order linearized relative entropy upper bound recursion (`eqn:const_3`):
`Rbar + dt * (klRateGaussianClosedForm σ H Pbar + (klRateGrad σ H Pbar * (P - Pbar)).trace) +
omega`. -/
noncomputable def klRateLinearizedStep {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (dt Rbar omega : ℝ)
    (Pbar P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Rbar + dt * (klRateGaussianClosedForm σ H Pbar +
    (klRateGrad σ H Pbar * (P - Pbar)).trace) + omega

theorem klRateLinearizedStep_def {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (dt Rbar omega : ℝ)
    (Pbar P : Matrix (Fin n) (Fin n) ℝ) :
    klRateLinearizedStep σ H dt Rbar omega Pbar P =
      Rbar + dt * (klRateGaussianClosedForm σ H Pbar +
        (klRateGrad σ H Pbar * (P - Pbar)).trace) + omega := rfl

/-- At the reference covariance `P = Pbar` and zero slack `omega = 0`, `klRateLinearizedStep`
reduces to the exact nonlinear Euler step `Rbar + dt * klRateGaussianClosedForm σ H Pbar`. -/
@[simp, grind =]
theorem klRateLinearizedStep_self {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (dt Rbar : ℝ) (Pbar : Matrix (Fin n) (Fin n) ℝ) :
    klRateLinearizedStep σ H dt Rbar 0 Pbar Pbar =
      Rbar + dt * klRateGaussianClosedForm σ H Pbar := by
  simp [klRateLinearizedStep_def]

/-- `klRateLinearizedStep` preserves affine combinations in `(Rbar, omega, P)`. -/
theorem klRateLinearizedStep_affine {n : ℕ} (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (dt : ℝ)
    (R₁ R₂ omega₁ omega₂ : ℝ) (Pbar P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    klRateLinearizedStep σ H dt (a * R₁ + b * R₂) (a * omega₁ + b * omega₂)
        Pbar (a • P₁ + b • P₂) =
      a * klRateLinearizedStep σ H dt R₁ omega₁ Pbar P₁ +
        b * klRateLinearizedStep σ H dt R₂ omega₂ Pbar P₂ := by
  simp only [klRateLinearizedStep_def, matrix_affine_sub Pbar P₁ P₂ hab,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => enter [1, 2, 2, 1]; rw [real_affine_const (klRateGaussianClosedForm σ H Pbar) hab]
  ring

/-! ### Section 3: Convexification of MSE Upper Bound & First-Order Optimality -/

/-- Partial derivative of `mseUpperBound P R lam` with respect to `lam` at
`(Pbar, Rbar, lamBar)`. -/
noncomputable def mseUpperBoundDerivLam {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ) : ℝ :=
  lamBar⁻¹ * ((1 - (2 * lamBar) • Pbar)⁻¹ * Pbar).trace -
    (lamBar ^ 2)⁻¹ * (Rbar - (1 / 2 : ℝ) * Real.log (1 - (2 * lamBar) • Pbar).det)

theorem mseUpperBoundDerivLam_def {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ) :
    mseUpperBoundDerivLam Pbar Rbar lamBar =
      lamBar⁻¹ * ((1 - (2 * lamBar) • Pbar)⁻¹ * Pbar).trace -
        (lamBar ^ 2)⁻¹ * (Rbar - (1 / 2 : ℝ) * Real.log (1 - (2 * lamBar) • Pbar).det) := rfl

/-- Matrix gradient of `mseUpperBound P R lam` with respect to `P` at `(Pbar, lamBar)`. -/
noncomputable def mseUpperBoundGradP {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - (2 * lamBar) • Pbar)⁻¹

theorem mseUpperBoundGradP_def {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) :
    mseUpperBoundGradP Pbar lamBar = (1 - (2 * lamBar) • Pbar)⁻¹ := rfl

/-- Symmetry (Hermitianness) of `mseUpperBoundGradP Pbar lamBar` when `Pbar` is Hermitian. -/
theorem isHermitian_mseUpperBoundGradP {n : ℕ}
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hP : Pbar.IsHermitian) (lamBar : ℝ) :
    (mseUpperBoundGradP Pbar lamBar).IsHermitian := by
  rw [mseUpperBoundGradP_def, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (Matrix.isHermitian_one.sub (hP.smul (by simp [IsSelfAdjoint]))).eq]

/-- Partial derivative of `mseUpperBound P R lam` with respect to `R` at `lamBar`. -/
noncomputable def mseUpperBoundDerivR (lamBar : ℝ) : ℝ := lamBar⁻¹

theorem mseUpperBoundDerivR_def (lamBar : ℝ) : mseUpperBoundDerivR lamBar = lamBar⁻¹ := rfl

/-- Derivative of `lam ↦ mseUpperBound Pbar Rbar lam` at `lamBar` when `lamBar ≠ 0` and
`0 < (1 - (2 * lamBar) • Pbar).det`. -/
theorem hasDerivAt_mseUpperBound_lam {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (hlam : lamBar ≠ 0) (hdet : 0 < (1 - (2 * lamBar) • Pbar).det) :
    HasDerivAt (fun lam ↦ mseUpperBound Pbar Rbar lam)
      (mseUpperBoundDerivLam Pbar Rbar lamBar) lamBar := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun lam ↦ 1 - (2 * lam) • Pbar
  have hlog := (hasFDerivAt_log_det (M lamBar) hdet.ne').comp_hasDerivAt lamBar
    (hasDerivAt_one_sub_two_smul Pbar lamBar)
  have hnum : HasDerivAt (fun lam ↦ -(1 / 2 : ℝ) * Real.log (M lam).det + Rbar)
      (((M lamBar)⁻¹ * Pbar).trace) lamBar := by
    refine ((hlog.const_mul (-(1 / 2 : ℝ))).add_const Rbar).congr_deriv ?_
    change -(1 / 2 : ℝ) * ((M lamBar)⁻¹ * (-((2 : ℝ) • Pbar))).trace = ((M lamBar)⁻¹ * Pbar).trace
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    ring
  have hprod : HasDerivAt (fun lam ↦ lam⁻¹ * (-(1 / 2 : ℝ) * Real.log (M lam).det + Rbar))
      (-(lamBar ^ 2)⁻¹ * (-(1 / 2 : ℝ) * Real.log (M lamBar).det + Rbar) +
        lamBar⁻¹ * ((M lamBar)⁻¹ * Pbar).trace) lamBar :=
    (hasDerivAt_inv hlam).mul hnum
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦
    (mseUpperBound_def Pbar Rbar lam).symm)).congr_deriv ?_
  rw [mseUpperBoundDerivLam_def]; ring

/-- Fréchet derivative of `P ↦ mseUpperBound P Rbar lamBar` at `Pbar` when `lamBar ≠ 0` and
`0 < (1 - (2 * lamBar) • Pbar).det`: `dP ↦ (mseUpperBoundGradP Pbar lamBar * dP).trace`. -/
theorem hasFDerivAt_mseUpperBound_P {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (hlam : lamBar ≠ 0) (hdet : 0 < (1 - (2 * lamBar) • Pbar).det) :
    HasFDerivAt (fun P ↦ mseUpperBound P Rbar lamBar)
      (traceMulCLM (mseUpperBoundGradP Pbar lamBar)) Pbar := by
  let N : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun P ↦ 1 - (2 * lamBar) • P
  have hlog := (hasFDerivAt_log_det (N Pbar) hdet.ne').comp Pbar
    (hasFDerivAt_one_sub_two_smul Pbar lamBar)
  have hfull := ((hlog.const_mul (-(1 / 2 : ℝ))).add_const Rbar).const_mul lamBar⁻¹
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun P ↦
    (mseUpperBound_def P Rbar lamBar).symm)).congr_fderiv ?_
  ext dP
  change lamBar⁻¹ * (-(1 / 2 : ℝ) *
      (traceMulCLM (N Pbar)⁻¹) (-(2 * lamBar) • dP)) =
    (traceMulCLM (mseUpperBoundGradP Pbar lamBar)) dP
  simp only [traceMulCLM_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  dsimp only [N, mseUpperBoundGradP]
  field_simp

/-- Derivative of `R ↦ mseUpperBound Pbar R lamBar` at `Rbar`. -/
theorem hasDerivAt_mseUpperBound_R {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ) :
    HasDerivAt (fun R ↦ mseUpperBound Pbar R lamBar) (mseUpperBoundDerivR lamBar) Rbar := by
  have h := ((hasDerivAt_id' Rbar).const_add
    (-(1 / 2 : ℝ) * Real.log (1 - (2 * lamBar) • Pbar).det)).const_mul lamBar⁻¹
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun R ↦
    (mseUpperBound_def Pbar R lamBar).symm)).congr_deriv ?_
  rw [mseUpperBoundDerivR_def]; ring

/-- First-order stationarity function `\psi_k(P, R, \lambda)` (`eqn:FON_cond`):
`\lambda \mathrm{tr}((I - 2\lambda P)^{-1} P) + (1/2) \ln\det(I - 2\lambda P) - R`. -/
noncomputable def mseStationarity {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (R lam : ℝ) : ℝ :=
  lam * ((1 - (2 * lam) • P)⁻¹ * P).trace +
    (1 / 2 : ℝ) * Real.log (1 - (2 * lam) • P).det - R

theorem mseStationarity_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (R lam : ℝ) :
    mseStationarity P R lam = lam * ((1 - (2 * lam) • P)⁻¹ * P).trace +
      (1 / 2 : ℝ) * Real.log (1 - (2 * lam) • P).det - R := rfl

/-- Relation between `mseUpperBoundDerivLam P R lam` and `mseStationarity P R lam` for
`lam ≠ 0`. -/
theorem mseUpperBoundDerivLam_eq_div_mseStationarity {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    mseUpperBoundDerivLam P R lam = mseStationarity P R lam / lam ^ 2 := by
  rw [mseUpperBoundDerivLam_def, mseStationarity_def]; field_simp; ring

/-- Equivalence between vanishing of `\partial \epsilon^{\mathrm{ub}} / \partial \lambda` and
the stationarity condition `\psi = 0` (`eqn:FON_cond`) for `lam ≠ 0`. -/
theorem mseUpperBoundDerivLam_eq_zero_iff {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    mseUpperBoundDerivLam P R lam = 0 ↔ mseStationarity P R lam = 0 := by
  rw [mseUpperBoundDerivLam_eq_div_mseStationarity P R hlam,
    div_eq_zero_iff, sq_eq_zero_iff, or_iff_left hlam]

private lemma trace_one_sub_smul_inv_mul_eq_sum_eigenvalues {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) {c : ℝ}
    (hc : ∀ i : Fin n, 1 - c * hP.eigenvalues i ≠ 0) :
    ((1 - c • P)⁻¹ * P).trace =
      ∑ i : Fin n, (1 - c * hP.eigenvalues i)⁻¹ * hP.eigenvalues i := by
  let U : Matrix (Fin n) (Fin n) ℝ := hP.eigenvectorUnitary
  have hU_right : U * star U = 1 := Unitary.mul_star_self_of_mem hP.eigenvectorUnitary.2
  have hU_left : star U * U = 1 := Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.2
  let D1 : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j ↦ 1 - c * hP.eigenvalues j
  let D1' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j ↦ (1 - c * hP.eigenvalues j)⁻¹
  have hD_prod : D1 * D1' = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hc i)]
    · simp [hij]
  have h1cP : 1 - c • P = U * D1 * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, id_eq, U, D1] using
      hP.one_sub_smul_eq_conjStarAlgAut_diagonal c
  have hP_spec : P = U * Matrix.diagonal hP.eigenvalues * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, U] using hP.spectral_theorem
  have hinv : (1 - c • P)⁻¹ = U * D1' * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc (1 - c • P) * (U * D1' * star U) = U * (D1 * (star U * U) * D1') * star U := by
          rw [h1cP]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_left, Matrix.mul_one, hD_prod, Matrix.mul_one, hU_right]
  have hmul : (1 - c • P)⁻¹ * P = U * (D1' * Matrix.diagonal hP.eigenvalues) * star U := by
    calc (1 - c • P)⁻¹ * P =
          (U * D1' * star U) * (U * Matrix.diagonal hP.eigenvalues * star U) := by
          rw [hinv, ← hP_spec]
      _ = U * (D1' * ((star U * U) * Matrix.diagonal hP.eigenvalues)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D1' * Matrix.diagonal hP.eigenvalues) * star U := by rw [hU_left, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hU_left, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

private lemma scalar_convex_aux_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x ^ 2 / (2 * (1 - x) ^ 2) - x / (1 - x) - Real.log (1 - x) := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (1 - t) ^ 2) - t / (1 - t) - Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (t ^ 2 / (1 - t) ^ 3) t := by
    intro t ht; have h1t : 1 - t ≠ 0 := sub_ne_zero.2 ht.2.ne'
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hden1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) ^ 2) (-4 * (1 - t)) t := by
      convert (hsub.pow 2).const_mul (2 : ℝ) using 1; ring
    have hq1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (1 - s) ^ 2)) (t / (1 - t) ^ 3) t := by
      refine ((hasDerivAt_pow 2 t).div hden1 (by positivity)).congr_deriv ?_
      field_simp [h1t]; ring
    have hq2 : HasDerivAt (fun s : ℝ ↦ s / (1 - s)) (1 / (1 - t) ^ 2) t := by
      refine ((hasDerivAt_id' t).div hsub h1t).congr_deriv ?_; field_simp [h1t]; ring
    refine ((hq1.sub hq2).sub (hsub.log h1t)).congr_deriv ?_; field_simp [h1t]; ring
  have hmono : StrictMonoOn h (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ico] at ht; exact div_pos (sq_pos_of_pos ht.1) (pow_pos (sub_pos.2 ht.2) 3)
  simpa only [show h 0 = 0 by simp [h]] using hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0.le, hx1⟩ hx0

private lemma pencil_set_eq_Ioo {n : ℕ} (hn : 0 < n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    ∃ lamMax : ℝ, 0 < lamMax ∧
      {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} = Set.Ioo 0 lamMax := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ hP.1.eigenvalues
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmax_pos : 0 < hP.1.eigenvalues i0 := hP.eigenvalues_pos i0
  refine ⟨(2 * hP.1.eigenvalues i0)⁻¹, inv_pos.2 (by positivity), ?_⟩
  ext lam; have hspec := hP.1.posDef_one_sub_smul_iff (2 * lam)
  rw [Set.mem_ofPred_eq, hspec, Set.mem_Ioo]
  refine ⟨fun ⟨hlam, hall⟩ ↦ ⟨hlam, ?_⟩, fun ⟨hlam, hlt⟩ ↦ ⟨hlam, fun i ↦ ?_⟩⟩
  · rw [← one_div, lt_div_iff₀ (by positivity : 0 < 2 * hP.1.eigenvalues i0)]; linarith [hall i0]
  · have h1 := mul_le_mul_of_nonneg_left (hi0 i (Finset.mem_univ i)) (by positivity : 0 ≤ 2 * lam)
    have h2 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * hP.1.eigenvalues i0)
    rw [inv_mul_cancel₀ (by positivity)] at h2; linarith

/-- Existence of the upper pencil threshold `lamMax > 0`, domain characterization
`{lam | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} = Set.Ioo 0 lamMax`, differentiability, and strict
monotonicity of `mseUpperBoundDerivLam P R` on `Set.Ioo 0 lamMax`. -/
theorem strictMonoOn_mseUpperBound_deriv {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R : ℝ} (hR : 0 ≤ R) :
    ∃ lamMax : ℝ, 0 < lamMax ∧
      {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} = Set.Ioo 0 lamMax ∧
      (∀ lam ∈ Set.Ioo 0 lamMax,
        HasDerivAt (mseUpperBound P R) (mseUpperBoundDerivLam P R lam) lam) ∧
      StrictMonoOn (mseUpperBoundDerivLam P R) (Set.Ioo 0 lamMax) := by
  obtain ⟨lamMax, hlamMax_pos, hset⟩ := pencil_set_eq_Ioo hn hP
  refine ⟨lamMax, hlamMax_pos, hset, fun lam hlam ↦ ?_, ?_⟩
  · have hmem : lam ∈ {l : ℝ | 0 < l ∧ (1 - (2 * l) • P).PosDef} := hset.symm ▸ hlam
    exact hasDerivAt_mseUpperBound_lam P R lam hmem.1.ne' hmem.2.det_pos
  · let μ : Fin n → ℝ := hP.1.eigenvalues
    let term : Fin n → ℝ → ℝ := fun i lam ↦
      μ i * (lam * (1 - 2 * lam * μ i))⁻¹ + Real.log (1 - 2 * lam * μ i) / (2 * lam ^ 2)
    let g : ℝ → ℝ := fun lam ↦ (∑ i : Fin n, term i lam) - R * (lam ^ 2)⁻¹
    have hsub_pos : ∀ lam ∈ Set.Ioo 0 lamMax, ∀ i : Fin n, 0 < 1 - 2 * lam * μ i :=
      fun lam hlam i ↦ by
        have hspec := (hP.1.posDef_one_sub_smul_iff (2 * lam)).1 (hset.symm ▸ hlam).2
        exact sub_pos.2 (hspec i)
    have heq_g : Set.EqOn (mseUpperBoundDerivLam P R) g (Set.Ioo 0 lamMax) := by
      intro lam hlam; have hlam_ne : lam ≠ 0 := hlam.1.ne'
      rw [mseUpperBoundDerivLam_eq_div_mseStationarity P R hlam_ne, mseStationarity_def]
      have htr := trace_one_sub_smul_inv_mul_eq_sum_eigenvalues hP.1
        (fun i ↦ (hsub_pos lam hlam i).ne')
      have hdet := hP.1.det_one_sub_smul (2 * lam)
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
      have hlog : Real.log (1 - (2 * lam) • P).det =
          ∑ i : Fin n, Real.log (1 - 2 * lam * μ i) := by
        rw [hdet, Real.log_prod fun i _ ↦ (hsub_pos lam hlam i).ne']
      rw [htr, hlog]; simp only [g, term, Finset.sum_add_distrib]
      have hs1 : (lam * ∑ i : Fin n, (1 - 2 * lam * μ i)⁻¹ * μ i) / lam ^ 2 =
          ∑ i : Fin n, μ i * (lam * (1 - 2 * lam * μ i))⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs := (hsub_pos lam hlam i).ne'; field_simp [hlam_ne, hs]
      have hs2 : ((1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - 2 * lam * μ i)) / lam ^ 2 =
          ∑ i : Fin n, Real.log (1 - 2 * lam * μ i) / (2 * lam ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [sub_div, add_div, hs1, hs2, div_eq_mul_inv R]
    have hg_deriv : ∀ lam ∈ Set.Ioo 0 lamMax, HasDerivAt g
        ((2 * R + ∑ i : Fin n, ((2 * lam * μ i) ^ 2 / (2 * (1 - 2 * lam * μ i) ^ 2) -
          (2 * lam * μ i) / (1 - 2 * lam * μ i) - Real.log (1 - 2 * lam * μ i))) /
          lam ^ 3) lam := by
      intro lam hlam; have hlam_ne : lam ≠ 0 := hlam.1.ne'
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (term i)
          (((2 * lam * μ i) ^ 2 / (2 * (1 - 2 * lam * μ i) ^ 2) -
            (2 * lam * μ i) / (1 - 2 * lam * μ i) -
            Real.log (1 - 2 * lam * μ i)) / lam ^ 3) lam := by
        intro i _; have hs : 1 - 2 * lam * μ i ≠ 0 := (hsub_pos lam hlam i).ne'
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t * μ i) (-2 * μ i) lam :=
          ((hasDerivAt_const lam (1 : ℝ)).sub
            (((hasDerivAt_id' lam).const_mul (2 : ℝ)).mul_const (μ i))).congr_deriv (by ring)
        have hdenA : HasDerivAt (fun t : ℝ ↦ t * (1 - 2 * t * μ i)) (1 - 4 * lam * μ i) lam :=
          ((hasDerivAt_id' lam).mul hlin).congr_deriv (by ring)
        have hdenB : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * lam) lam := by
          convert (hasDerivAt_pow 2 lam).const_mul (2 : ℝ) using 1; ring
        refine ((hdenA.inv (mul_ne_zero hlam_ne hs)).const_mul (μ i) |>.add
          ((hlin.log hs).div hdenB (by positivity : 2 * lam ^ 2 ≠ 0))).congr_deriv ?_
        set s : ℝ := 1 - 2 * lam * μ i; have hs' : s ≠ 0 := hs
        have h4 : 1 - 4 * lam * μ i = 2 * s - 1 := by simp only [s]; ring
        have h2 : 2 * lam * μ i = 1 - s := by simp only [s]; ring
        rw [h4, h2]; field_simp [hlam_ne, hs']; ring
      have hR_deriv : HasDerivAt (fun t : ℝ ↦ R * (t ^ 2)⁻¹) (-2 * R / lam ^ 3) lam := by
        refine (((hasDerivAt_pow 2 lam).inv (sq_pos_of_pos hlam.1).ne').const_mul R).congr_deriv ?_
        simp only [Nat.cast_ofNat]; field_simp [hlam_ne]; ring
      refine ((HasDerivAt.fun_sum hterm).sub hR_deriv).congr_deriv ?_
      rw [← Finset.sum_div, div_sub_div_same]
      congr 1
      ring
    have hg_mono : StrictMonoOn g (Set.Ioo 0 lamMax) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 lamMax)
        (fun lam hlam ↦ (hg_deriv lam hlam).continuousAt.continuousWithinAt)
        (fun lam hlam ↦ (hg_deriv lam (interior_subset hlam)).hasDerivWithinAt) fun lam hlam ↦ ?_
      rw [interior_Ioo] at hlam
      have hsum_pos := Finset.sum_pos (fun i _ ↦ scalar_convex_aux_pos
        (mul_pos (mul_pos two_pos hlam.1) (hP.eigenvalues_pos i))
        (sub_pos.1 (hsub_pos lam hlam i))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact div_pos (by linarith) (pow_pos hlam.1 3)
    exact hg_mono.congr heq_g.symm

private lemma strictConvexOn_mseUpperBound_of_nonneg {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R : ℝ} (hR : 0 ≤ R) :
    StrictConvexOn ℝ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} (mseUpperBound P R) := by
  obtain ⟨lamMax, _, hset, hderiv, hmono⟩ := strictMonoOn_mseUpperBound_deriv hn hP hR
  rw [hset]
  have hcont : ContinuousOn (mseUpperBound P R) (Set.Ioo 0 lamMax) :=
    fun lam hlam ↦ (hderiv lam hlam).continuousAt.continuousWithinAt
  have hderiv_eq : Set.EqOn (deriv (mseUpperBound P R))
      (mseUpperBoundDerivLam P R) (Set.Ioo 0 lamMax) :=
    deriv_eqOn isOpen_Ioo fun lam hlam ↦ (hderiv lam hlam).hasDerivWithinAt
  have hmono' : StrictMonoOn (deriv (mseUpperBound P R)) (interior (Set.Ioo 0 lamMax)) := by
    rw [interior_Ioo]; exact hmono.congr hderiv_eq.symm
  exact hmono'.strictConvexOn_of_deriv (convex_Ioo 0 lamMax) hcont

/-- Strict convexity of `lam ↦ mseUpperBound P R lam` on
`{lam | 0 < lam ∧ (1 - (2 * lam) • P).PosDef}` for positive-definite `P` in dimension `0 < n`
and `0 < R`. -/
theorem strictConvexOn_mseUpperBound {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R : ℝ} (hR : 0 < R) :
    StrictConvexOn ℝ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} (mseUpperBound P R) :=
  strictConvexOn_mseUpperBound_of_nonneg hn hP hR.le

/-- Convexity of `lam ↦ mseUpperBound P R lam` on `{lam | 0 < lam ∧ (1 - (2 * lam) • P).PosDef}`
for positive-definite `P` in dimension `0 < n` and `0 ≤ R`. -/
theorem convexOn_mseUpperBound {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R : ℝ} (hR : 0 ≤ R) :
    ConvexOn ℝ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} (mseUpperBound P R) :=
  (strictConvexOn_mseUpperBound_of_nonneg hn hP hR).convexOn

/-- Strict positivity of `mseStationarity P 0 lam` for any nonzero `lam` in the positive-definite
pencil domain when `0 < n` and `P.PosDef`. -/
theorem mseStationarity_pos_of_zero_entropy {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {lam : ℝ}
    (hlam : lam ≠ 0) (hPos : (1 - (2 * lam) • P).PosDef) :
    0 < mseStationarity P 0 lam := by
  have heig := (hP.1.posDef_one_sub_smul_iff (2 * lam)).1 hPos
  have hsub_pos : ∀ i : Fin n, 0 < 1 - 2 * lam * hP.1.eigenvalues i := fun i ↦ sub_pos.2 (heig i)
  have htr := trace_one_sub_smul_inv_mul_eq_sum_eigenvalues hP.1 (fun i ↦ (hsub_pos i).ne')
  have hdet := hP.1.det_one_sub_smul (2 * lam)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hlog : Real.log (1 - (2 * lam) • P).det =
      ∑ i : Fin n, Real.log (1 - 2 * lam * hP.1.eigenvalues i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (hsub_pos i).ne']
  rw [mseStationarity_def, htr, hlog, sub_zero, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set s : ℝ := 1 - 2 * lam * hP.1.eigenvalues i
  have hs_pos : 0 < s := hsub_pos i
  have hs_ne_one : s ≠ 1 := fun h1 ↦ by
    have hmul0 : 2 * lam * hP.1.eigenvalues i = 0 := by linarith
    rcases mul_eq_zero.1 hmul0 with h2l | hμ
    · rcases mul_eq_zero.1 h2l with h2 | hl <;> [exact two_ne_zero h2; exact hlam hl]
    · exact (hP.eigenvalues_pos i).ne' hμ
  have hlog_lt := Real.log_lt_sub_one_of_pos (inv_pos.2 hs_pos)
    (fun h1 ↦ hs_ne_one (inv_eq_one.1 h1))
  rw [Real.log_inv] at hlog_lt
  have halg : lam * (s⁻¹ * hP.1.eigenvalues i) + (1 / 2 : ℝ) * Real.log s =
      (1 / 2 : ℝ) * ((s⁻¹ - 1) - (-Real.log s)) := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have h1s : 1 - s = 2 * lam * hP.1.eigenvalues i := by simp [s]
    field_simp [hs_ne]; linarith
  rw [halg]; linarith

/-- Any stationary point (`mseStationarity P R lam = 0`) in `{l | 0 < l ∧ (1 - (2 * l) • P).PosDef}`
with `0 < n` and `P.PosDef` necessarily has `0 < R`. -/
theorem pos_of_mseStationarity_eq_zero {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R lam : ℝ}
    (hlam : lam ≠ 0) (hPos : (1 - (2 * lam) • P).PosDef)
    (hstat : mseStationarity P R lam = 0) : 0 < R := by
  have h0 : mseStationarity P 0 lam - R = mseStationarity P R lam := by
    simp only [mseStationarity_def]; ring
  have hpos := mseStationarity_pos_of_zero_entropy hn hP hlam hPos; linarith

/-- Global optimality and uniqueness of a stationary point `mseStationarity P R lam = 0` on
`{lam' | 0 < lam' ∧ (1 - (2 * lam') • P).PosDef}`. -/
theorem isMinOn_mseUpperBound_of_mseStationarity_eq_zero {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R lam : ℝ}
    (hlam : 0 < lam) (hPos : (1 - (2 * lam) • P).PosDef)
    (hstat : mseStationarity P R lam = 0) :
    IsMinOn (mseUpperBound P R) {lam' : ℝ | 0 < lam' ∧ (1 - (2 * lam') • P).PosDef} lam ∧
      ∀ lam' ∈ {lam' : ℝ | 0 < lam' ∧ (1 - (2 * lam') • P).PosDef},
        IsMinOn (mseUpperBound P R)
          {lam' : ℝ | 0 < lam' ∧ (1 - (2 * lam') • P).PosDef} lam' → lam' = lam := by
  have hR : 0 < R := pos_of_mseStationarity_eq_zero hn hP hlam.ne' hPos hstat
  obtain ⟨lamMax, _, hset, hderiv, hmono⟩ := strictMonoOn_mseUpperBound_deriv hn hP hR.le
  rw [hset]
  have hlam_mem : lam ∈ Set.Ioo 0 lamMax := hset ▸ ⟨hlam, hPos⟩
  have hderiv_zero := (mseUpperBoundDerivLam_eq_zero_iff P R hlam.ne').2 hstat
  have hanti : StrictAntiOn (mseUpperBound P R) (Set.Ioo 0 lamMax ∩ Set.Iic lam) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg ((convex_Ioo 0 lamMax).inter (convex_Iic lam))
      (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx).1).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_inter, interior_Ioo, interior_Iic] at hx
    simpa only [hderiv_zero] using hmono hx.1 hlam_mem hx.2
  have hsmono : StrictMonoOn (mseUpperBound P R) (Set.Ioo 0 lamMax ∩ Set.Ici lam) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos ((convex_Ioo 0 lamMax).inter (convex_Ici lam))
      (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx).1).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_inter, interior_Ioo, interior_Ici] at hx
    simpa only [hderiv_zero] using hmono hlam_mem hx.1 hx.2
  have hstrict : ∀ x ∈ Set.Ioo 0 lamMax, x ≠ lam →
      mseUpperBound P R lam < mseUpperBound P R x := fun x hx hne ↦ by
    rcases lt_trichotomy x lam with hlt | rfl | hgt
    · exact hanti ⟨hx, hlt.le⟩ ⟨hlam_mem, le_rfl⟩ hlt
    · exact absurd rfl hne
    · exact hsmono ⟨hlam_mem, le_rfl⟩ ⟨hx, hgt.le⟩ hgt
  refine ⟨fun x hx ↦ ?_, fun y hy hy_min ↦ ?_⟩
  · by_cases hxy : x = lam <;> [subst hxy; exact (hstrict x hx hxy).le]; exact le_rfl
  · by_contra hne
    have h1 := hstrict y hy hne
    have h2 : mseUpperBound P R y ≤ mseUpperBound P R lam := hy_min hlam_mem; linarith

/-- Partial derivative of `mseStationarity P R lam` with respect to `lam` at `(Pbar, lamBar)`
(repaired form `2 * lamBar * tr((I - 2 * lamBar * Pbar)^{-2} Pbar^2)`). -/
noncomputable def mseStationarityDerivLam {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) : ℝ :=
  2 * lamBar * (((1 - (2 * lamBar) • Pbar)⁻¹) ^ 2 * Pbar ^ 2).trace

theorem mseStationarityDerivLam_def {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) :
    mseStationarityDerivLam Pbar lamBar =
      2 * lamBar * (((1 - (2 * lamBar) • Pbar)⁻¹) ^ 2 * Pbar ^ 2).trace := rfl

/-- Matrix gradient of `mseStationarity P R lam` with respect to `P` at `(Pbar, lamBar)`:
`lamBar • ((I - 2 * lamBar * Pbar)^{-2} - (I - 2 * lamBar * Pbar)^{-1})`. -/
noncomputable def mseStationarityGradP {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lamBar • (((1 - (2 * lamBar) • Pbar)⁻¹) ^ 2 - (1 - (2 * lamBar) • Pbar)⁻¹)

theorem mseStationarityGradP_def {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (lamBar : ℝ) :
    mseStationarityGradP Pbar lamBar =
      lamBar • (((1 - (2 * lamBar) • Pbar)⁻¹) ^ 2 - (1 - (2 * lamBar) • Pbar)⁻¹) := rfl

/-- Symmetry (Hermitianness) of `mseStationarityGradP Pbar lamBar` when `Pbar` is Hermitian. -/
theorem isHermitian_mseStationarityGradP {n : ℕ}
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hP : Pbar.IsHermitian) (lamBar : ℝ) :
    (mseStationarityGradP Pbar lamBar).IsHermitian := by
  rw [mseStationarityGradP_def]
  have hinv := isHermitian_mseUpperBoundGradP hP lamBar
  exact ((hinv.pow 2).sub hinv).smul (by simp [IsSelfAdjoint])

/-- Partial derivative of `mseStationarity P R lam` with respect to `R`. -/
noncomputable def mseStationarityDerivR : ℝ := -1

theorem mseStationarityDerivR_def : mseStationarityDerivR = -1 := rfl

/-- Derivative of `lam ↦ mseStationarity Pbar Rbar lam` at `lamBar` when
`0 < (1 - (2 * lamBar) • Pbar).det`. -/
theorem hasDerivAt_mseStationarity_lam {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (hdet : 0 < (1 - (2 * lamBar) • Pbar).det) :
    HasDerivAt (fun lam ↦ mseStationarity Pbar Rbar lam)
      (mseStationarityDerivLam Pbar lamBar) lamBar := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun lam ↦ 1 - (2 * lam) • Pbar
  let A : Matrix (Fin n) (Fin n) ℝ := M lamBar
  have hM := hasDerivAt_one_sub_two_smul Pbar lamBar
  have hinv : HasDerivAt (fun lam ↦ (M lam)⁻¹) ((2 : ℝ) • (A⁻¹ * Pbar * A⁻¹)) lamBar := by
    refine ((hasFDerivAt_matrix_inv A hdet.ne').comp_hasDerivAt lamBar hM).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul]
  have htr_inv : HasDerivAt (fun lam ↦ ((M lam)⁻¹ * Pbar).trace)
      (2 * (A⁻¹ * Pbar * A⁻¹ * Pbar).trace) lamBar := by
    refine (hasDerivAt_trace (hinv.mul_const Pbar)).congr_deriv ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hterm1 : HasDerivAt (fun lam ↦ lam * ((M lam)⁻¹ * Pbar).trace)
      ((A⁻¹ * Pbar).trace + lamBar * (2 * (A⁻¹ * Pbar * A⁻¹ * Pbar).trace)) lamBar :=
    ((hasDerivAt_id' lamBar).mul htr_inv).congr_deriv (by simp [A, M])
  have hlog : HasDerivAt (fun lam ↦ Real.log (M lam).det) (-2 * (A⁻¹ * Pbar).trace) lamBar := by
    refine ((hasFDerivAt_log_det A hdet.ne').comp_hasDerivAt lamBar hM).congr_deriv ?_
    change (A⁻¹ * (-((2 : ℝ) • Pbar))).trace = -2 * (A⁻¹ * Pbar).trace
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    ring
  have hfull := (hterm1.add (hlog.const_mul (1 / 2 : ℝ))).sub_const Rbar
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦
    (mseStationarity_def Pbar Rbar lam).symm)).congr_deriv ?_
  have hsq_eq : (A⁻¹ * Pbar * A⁻¹ * Pbar).trace = (A⁻¹ ^ 2 * Pbar ^ 2).trace := by
    congr 1
    calc A⁻¹ * Pbar * A⁻¹ * Pbar = A⁻¹ * (Pbar * A⁻¹) * Pbar := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A⁻¹ * Pbar) * Pbar := by rw [inv_one_sub_smul_comm Pbar (2 * lamBar) hdet.ne']
      _ = A⁻¹ ^ 2 * Pbar ^ 2 := by simp only [sq, Matrix.mul_assoc]
  rw [mseStationarityDerivLam_def, ← hsq_eq]
  change (A⁻¹ * Pbar).trace + lamBar * (2 * (A⁻¹ * Pbar * A⁻¹ * Pbar).trace) +
      (1 / 2 : ℝ) * (-2 * (A⁻¹ * Pbar).trace) = 2 * lamBar * (A⁻¹ * Pbar * A⁻¹ * Pbar).trace
  ring

/-- Fréchet derivative of `P ↦ mseStationarity P Rbar lamBar` at `Pbar` when
`0 < (1 - (2 * lamBar) • Pbar).det`: `dP ↦ (mseStationarityGradP Pbar lamBar * dP).trace`. -/
theorem hasFDerivAt_mseStationarity_P {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (hdet : 0 < (1 - (2 * lamBar) • Pbar).det) :
    HasFDerivAt (fun P ↦ mseStationarity P Rbar lamBar)
      (traceMulCLM (mseStationarityGradP Pbar lamBar)) Pbar := by
  let N : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun P ↦ 1 - (2 * lamBar) • P
  let A : Matrix (Fin n) (Fin n) ℝ := N Pbar
  have hN := hasFDerivAt_one_sub_two_smul Pbar lamBar
  have hinv : HasFDerivAt (fun P : Matrix (Fin n) (Fin n) ℝ ↦ (1 - (2 * lamBar) • P)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹).comp
        (-(2 * lamBar) • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) Pbar :=
    (hasFDerivAt_matrix_inv A hdet.ne').comp Pbar hN
  have htr := hasFDerivAt_trace (hasFDerivAt_matMul hinv (hasFDerivAt_id (𝕜 := ℝ) Pbar))
  have hlog := (hasFDerivAt_log_det A hdet.ne').comp Pbar hN
  have hfull := ((htr.const_mul lamBar).add (hlog.const_mul (1 / 2 : ℝ))).sub_const Rbar
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun P ↦
    (mseStationarity_def P Rbar lamBar).symm)).congr_fderiv ?_
  ext dP
  have hA_mul : A⁻¹ * ((2 * lamBar) • Pbar) = A⁻¹ - 1 := by
    let _ := ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hdet.ne')).invertible
    have h2P : (2 * lamBar) • Pbar = 1 - A := by simp only [A, N, sub_sub_cancel]
    rw [h2P, Matrix.mul_sub, Matrix.mul_one, Matrix.inv_mul_of_invertible]
  have hgrad_id : lamBar • (A⁻¹ * ((2 * lamBar) • Pbar) * A⁻¹) =
      mseStationarityGradP Pbar lamBar := by
    rw [hA_mul, Matrix.sub_mul, Matrix.one_mul, ← sq]
    exact (mseStationarityGradP_def Pbar lamBar).symm
  rw [← hgrad_id]
  have hcomm : (A⁻¹ * dP * A⁻¹ * Pbar).trace = (A⁻¹ * Pbar * A⁻¹ * dP).trace := by
    rw [Matrix.mul_assoc (A⁻¹ * dP) A⁻¹ Pbar, Matrix.trace_mul_comm (A⁻¹ * dP) (A⁻¹ * Pbar),
      ← Matrix.mul_assoc]
  have h1 : ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹)
      ((-(2 * lamBar)) • (id dP))) = -(A⁻¹ * ((-(2 * lamBar)) • dP) * A⁻¹) := rfl
  have hbilin : ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).isBoundedBilinearMap.deriv
      ((1 - (2 * lamBar) • Pbar)⁻¹, id Pbar))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹)
        ((-(2 * lamBar)) • (id dP)), id dP) =
      (1 - (2 * lamBar) • Pbar)⁻¹ * (id dP) +
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹)
          ((-(2 * lamBar)) • (id dP))) * (id Pbar) :=
    IsBoundedBilinearMap.deriv_apply _ _ _
  have h2 : (traceNormedCLM n)
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).isBoundedBilinearMap.deriv
        ((1 - (2 * lamBar) • Pbar)⁻¹, id Pbar))
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹)
          ((-(2 * lamBar)) • (id dP)), id dP)) =
      (A⁻¹ * dP + (-(A⁻¹ * ((-(2 * lamBar)) • dP) * A⁻¹)) * Pbar).trace := by
    rw [hbilin, h1]; rfl
  have h3 : (traceMulCLM A⁻¹) ((-(2 * lamBar)) • (id dP)) =
      (A⁻¹ * ((-(2 * lamBar)) • dP)).trace := rfl
  have h4 : (traceMulCLM (lamBar • (A⁻¹ * ((2 * lamBar) • Pbar) * A⁻¹))) dP =
      ((lamBar • (A⁻¹ * ((2 * lamBar) • Pbar) * A⁻¹)) * dP).trace := rfl
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  change lamBar * (traceNormedCLM n
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).isBoundedBilinearMap.deriv
        ((1 - (2 * lamBar) • Pbar)⁻¹, id Pbar))
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹)
          ((-(2 * lamBar)) • (id dP)), id dP))) +
      (1 / 2 : ℝ) * (traceMulCLM A⁻¹) ((-(2 * lamBar)) • (id dP)) =
    (traceMulCLM (lamBar • (A⁻¹ * ((2 * lamBar) • Pbar) * A⁻¹))) dP
  rw [h2, h3, h4]
  simp only [Matrix.trace_add, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, hcomm]
  ring

/-- Derivative of `R ↦ mseStationarity Pbar R lamBar` at `Rbar`. -/
theorem hasDerivAt_mseStationarity_R {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ) :
    HasDerivAt (fun R ↦ mseStationarity Pbar R lamBar) mseStationarityDerivR Rbar := by
  have h := (hasDerivAt_const Rbar
    (lamBar * ((1 - (2 * lamBar) • Pbar)⁻¹ * Pbar).trace +
      (1 / 2 : ℝ) * Real.log (1 - (2 * lamBar) • Pbar).det)).sub (hasDerivAt_id' Rbar)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun R ↦
    (mseStationarity_def Pbar R lamBar).symm)).congr_deriv ?_
  rw [mseStationarityDerivR_def]; ring

/-- Linearized variational MSE upper bound constraint (`eqn:const_4`). -/
def mseLinearizedEq {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R lam eps_ub nu : ℝ) : Prop :=
  eps_ub = mseUpperBound Pbar Rbar lamBar +
    mseUpperBoundDerivLam Pbar Rbar lamBar * (lam - lamBar) +
    (mseUpperBoundGradP Pbar lamBar * (P - Pbar)).trace +
    mseUpperBoundDerivR lamBar * (R - Rbar) + nu

theorem mseLinearizedEq_def {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R lam eps_ub nu : ℝ) :
    mseLinearizedEq Pbar Rbar lamBar P R lam eps_ub nu ↔
      eps_ub = mseUpperBound Pbar Rbar lamBar +
        mseUpperBoundDerivLam Pbar Rbar lamBar * (lam - lamBar) +
        (mseUpperBoundGradP Pbar lamBar * (P - Pbar)).trace +
        mseUpperBoundDerivR lamBar * (R - Rbar) + nu := Iff.rfl

/-- At `(P, R, lam) = (Pbar, Rbar, lamBar)` and zero slack `nu = 0`, `mseLinearizedEq` reduces
to `eps_ub = mseUpperBound Pbar Rbar lamBar`. -/
@[simp, grind =]
theorem mseLinearizedEq_self {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar eps_ub : ℝ) :
    mseLinearizedEq Pbar Rbar lamBar Pbar Rbar lamBar eps_ub 0 ↔
      eps_ub = mseUpperBound Pbar Rbar lamBar := by simp [mseLinearizedEq_def]

/-- `mseLinearizedEq` is preserved under affine combinations. -/
theorem mseLinearizedEq_affine {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) (R₁ R₂ lam₁ lam₂ eps₁ eps₂ nu₁ nu₂ : ℝ)
    (h₁ : mseLinearizedEq Pbar Rbar lamBar P₁ R₁ lam₁ eps₁ nu₁)
    (h₂ : mseLinearizedEq Pbar Rbar lamBar P₂ R₂ lam₂ eps₂ nu₂) {a b : ℝ} (hab : a + b = 1) :
    mseLinearizedEq Pbar Rbar lamBar (a • P₁ + b • P₂) (a * R₁ + b * R₂)
      (a * lam₁ + b * lam₂) (a * eps₁ + b * eps₂) (a * nu₁ + b * nu₂) := by
  rw [mseLinearizedEq_def] at h₁ h₂ ⊢
  rw [h₁, h₂, matrix_affine_sub Pbar P₁ P₂ hab, real_affine_sub lamBar lam₁ lam₂ hab,
    real_affine_sub Rbar R₁ R₂ hab]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  conv_rhs => enter [1, 1, 1, 1]; rw [real_affine_const (mseUpperBound Pbar Rbar lamBar) hab]
  ring

/-- Linearized first-order stationarity constraint (`eqn:const_5`). -/
def mseStationarityLinearizedEq {n : ℕ} (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R lam nu' : ℝ) : Prop :=
  mseStationarity Pbar Rbar lamBar + mseStationarityDerivLam Pbar lamBar * (lam - lamBar) +
    (mseStationarityGradP Pbar lamBar * (P - Pbar)).trace +
    mseStationarityDerivR * (R - Rbar) + nu' = 0

theorem mseStationarityLinearizedEq_def {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R lam nu' : ℝ) :
    mseStationarityLinearizedEq Pbar Rbar lamBar P R lam nu' ↔
      mseStationarity Pbar Rbar lamBar + mseStationarityDerivLam Pbar lamBar * (lam - lamBar) +
        (mseStationarityGradP Pbar lamBar * (P - Pbar)).trace +
        mseStationarityDerivR * (R - Rbar) + nu' = 0 := Iff.rfl

/-- At `(P, R, lam) = (Pbar, Rbar, lamBar)` and zero slack `nu' = 0`,
`mseStationarityLinearizedEq` reduces to `mseStationarity Pbar Rbar lamBar = 0`. -/
@[simp, grind =]
theorem mseStationarityLinearizedEq_self {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ) :
    mseStationarityLinearizedEq Pbar Rbar lamBar Pbar Rbar lamBar 0 ↔
      mseStationarity Pbar Rbar lamBar = 0 := by simp [mseStationarityLinearizedEq_def]

/-- `mseStationarityLinearizedEq` is preserved under affine combinations. -/
theorem mseStationarityLinearizedEq_affine {n : ℕ}
    (Pbar : Matrix (Fin n) (Fin n) ℝ) (Rbar lamBar : ℝ)
    (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) (R₁ R₂ lam₁ lam₂ nu₁' nu₂' : ℝ)
    (h₁ : mseStationarityLinearizedEq Pbar Rbar lamBar P₁ R₁ lam₁ nu₁')
    (h₂ : mseStationarityLinearizedEq Pbar Rbar lamBar P₂ R₂ lam₂ nu₂')
    {a b : ℝ} (hab : a + b = 1) :
    mseStationarityLinearizedEq Pbar Rbar lamBar (a • P₁ + b • P₂)
      (a * R₁ + b * R₂) (a * lam₁ + b * lam₂) (a * nu₁' + b * nu₂') := by
  rw [mseStationarityLinearizedEq_def] at h₁ h₂ ⊢
  rw [matrix_affine_sub Pbar P₁ P₂ hab, real_affine_sub lamBar lam₁ lam₂ hab,
    real_affine_sub Rbar R₁ R₂ hab]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => enter [1, 1, 1, 1]; rw [real_affine_const (mseStationarity Pbar Rbar lamBar) hab]
  linear_combination a * h₁ + b * h₂

end Papers.arxiv_2607_16914
