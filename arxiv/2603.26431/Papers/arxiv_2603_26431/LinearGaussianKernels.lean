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

public import Papers.arxiv_2603_26431.ChainRuleEIG
public import Papers.arxiv_2603_26431.LinearGaussianDenominator

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear-Gaussian Observation Kernels, Discrete FIM, and Single-Stage Exactness

This module defines the discrete-time Fisher information matrix (FIM) increment and accumulator,
the linearization sensitivity chain rule, the multi-stage Gaussian tilting surrogate objective
$J_{\mathrm{tilt}}$, and linear-Gaussian sensor and stage observation kernels, and establishes
the binary active-sensor reduction, the KL-to-expected-log-density bridge, exact single-stage
Gaussian Bayes updating, and the closed-form single-stage mutual information formula
(`arXiv:2603.26431v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.26431».stageFIMIncrement`, `Papers.«arxiv-2603.26431».accumulatedFIM`,
  `Papers.«arxiv-2603.26431».hasFDerivAt_obs_comp_traj`,
  `Papers.«arxiv-2603.26431».tiltSurrogateObjective`,
  `Papers.«arxiv-2603.26431».tiltSurrogateObjectiveReal`: discrete-time FIM increments,
  accumulated precision updates, linearization sensitivity chain rule, and multi-stage Gaussian
  tilting surrogate objective.
* `Papers.«arxiv-2603.26431».lgSensorKernel`, `Papers.«arxiv-2603.26431».lgStageObsKernel`,
  `Papers.«arxiv-2603.26431».lgActiveKernel`,
  `Papers.«arxiv-2603.26431».lgStageObsKernel_eq_map_embedActive`,
  `Papers.«arxiv-2603.26431».channelMutualInfo_lgStageObsKernel_eq_lgActiveKernel`,
  `Papers.«arxiv-2603.26431».continuous_lgExpectedNegLogMarginal`,
  `Papers.«arxiv-2603.26431».toReal_channelMutualInfo_lgActiveKernel_eq_sub`: linear-Gaussian
  sensor and stage kernels, active-sensor reduction, continuity of the expected negative
  log-marginal, and KL-to-expected-log-density bridge.
* `Papers.«arxiv-2603.26431».lgPosteriorMean`, `Papers.«arxiv-2603.26431».lgPosteriorKernel`,
  `Papers.«arxiv-2603.26431».ae_posterior_lgActiveKernel_multivariateGaussian`,
  `Papers.«arxiv-2603.26431».channelMutualInfo_multivariateGaussian_lgActiveKernel`,
  `Papers.«arxiv-2603.26431».channelMutualInfo_multivariateGaussian_lgStageObsKernel`: exact
  single-stage Gaussian Bayes posterior and closed-form mutual information formula.

## Source correspondence

* Section 3.2 (`sections/eig_approximations.tex`, lines 103–191): instantaneous Fisher information
  contribution $F_i^\Delta$, linearization chain rule $H_{i, d} = \frac{\partial h_d}{\partial x}
  G(t_i)$, accumulated FIM recursion $F_0 = 0$, $F_{i+1} = F_i + F_{i+1}^\Delta$, and multi-stage
  Gaussian tilting surrogate $J_{\mathrm{tilt}}$.
* Section 4.2 (`sections/theoretical_results.tex`, lines 118–215): linear-Gaussian observation
  kernels, exact single-stage Gaussian Bayes updating, and mutual information representation.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

/-! ### Section 1: Discrete-time FIM increment, accumulator, chain rule, and tilting surrogate -/

section DiscreteFIMAndTilting

private lemma isSymm_finset_sum_lg {α n : Type*} (s : Finset α) (f : α → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Instantaneous discrete-time Fisher information matrix increment
$F_i^\Delta = \sum_j w_j H_j^\top R_j^{-1} H_j$ across sensors $j \in d$. -/
def stageFIMIncrement {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y] [DecidableEq ι_y]
    (w : d → ℝ) (H : d → Matrix ι_y ι_θ ℝ) (R : d → Matrix ι_y ι_y ℝ) : Matrix ι_θ ι_θ ℝ :=
  ∑ j : d, w j • ((H j).transpose * (R j)⁻¹ * H j)

/-- Definitional unfolding of `stageFIMIncrement`. -/
theorem stageFIMIncrement_def {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y] [DecidableEq ι_y]
    (w : d → ℝ) (H : d → Matrix ι_y ι_θ ℝ) (R : d → Matrix ι_y ι_y ℝ) :
    stageFIMIncrement w H R = ∑ j : d, w j • ((H j).transpose * (R j)⁻¹ * H j) := by rfl

/-- Symmetry of `stageFIMIncrement` whenever every sensor noise covariance $R_j$ is positive
definite. -/
theorem isSymm_stageFIMIncrement {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y] [DecidableEq ι_y]
    (w : d → ℝ) (H : d → Matrix ι_y ι_θ ℝ) {R : d → Matrix ι_y ι_y ℝ}
    (hR : ∀ j : d, (R j).PosDef) : (stageFIMIncrement w H R).IsSymm := by
  refine isSymm_finset_sum_lg Finset.univ _ fun j _ ↦ Matrix.IsSymm.smul ?_ (w j)
  have hRs : (R j).IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using (hR j).isHermitian
  have hRinv : ((R j)⁻¹).transpose = (R j)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRs.eq]
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hRinv,
    Matrix.mul_assoc]

/-- Hermitian symmetry of `stageFIMIncrement` whenever every sensor noise covariance $R_j$ is
positive definite. -/
theorem isHermitian_stageFIMIncrement {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : d → ℝ) (H : d → Matrix ι_y ι_θ ℝ)
    {R : d → Matrix ι_y ι_y ℝ} (hR : ∀ j : d, (R j).PosDef) :
    (stageFIMIncrement w H R).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using isSymm_stageFIMIncrement w H hR

/-- Positive semidefiniteness of `stageFIMIncrement` under nonnegative sampling weights
$0 \le w_j$ and positive-definite noise covariances $R_j$. -/
theorem posSemidef_stageFIMIncrement {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] [Finite ι_θ] {w : d → ℝ} (H : d → Matrix ι_y ι_θ ℝ)
    {R : d → Matrix ι_y ι_y ℝ} (hw : ∀ j : d, 0 ≤ w j) (hR : ∀ j : d, (R j).PosDef) :
    (stageFIMIncrement w H R).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ Matrix.PosSemidef.smul ?_ (hw j)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hR j).posSemidef.inv.conjTranspose_mul_mul_same (H j)

/-- Linearization sensitivity chain rule for an observation map $h_d$ composed with a state
trajectory $\theta \mapsto x(t_i; \theta, u)$ at a reference parameter $\theta_{\mathrm{ref}}$. -/
theorem hasFDerivAt_obs_comp_traj {E_θ E_x E_y : Type*}
    [NormedAddCommGroup E_θ] [NormedSpace ℝ E_θ]
    [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    {x_traj : E_θ → E_x} {h_d : E_x → E_y}
    {G_i : E_θ →L[ℝ] E_x} {Jx_d : E_x →L[ℝ] E_y} {θ_ref : E_θ}
    (hx : HasFDerivAt x_traj G_i θ_ref)
    (hh : HasFDerivAt h_d Jx_d (x_traj θ_ref)) :
    HasFDerivAt (fun θ ↦ h_d (x_traj θ)) (Jx_d.comp G_i) θ_ref :=
  hh.comp θ_ref hx

/-- Recursively accumulated Fisher information matrix $F_0 = 0$,
$F_{i+1} = F_i + F_{i+1}^\Delta$ over $M$ discrete stages. -/
def accumulatedFIM {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y] [DecidableEq ι_y]
    (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) : Fin (M + 1) → Matrix ι_θ ι_θ ℝ
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hk⟩ =>
      accumulatedFIM w H R ⟨k, Nat.lt_of_succ_lt hk⟩ +
        stageFIMIncrement (w ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
          (H ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (R ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

@[grind =]
theorem accumulatedFIM_mk_zero {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (h0 : 0 < M + 1) :
    accumulatedFIM w H R ⟨0, h0⟩ = 0 := by unfold accumulatedFIM; rfl

@[simp, grind =]
theorem accumulatedFIM_zero {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) : accumulatedFIM w H R 0 = 0 :=
  accumulatedFIM_mk_zero w H R (Nat.zero_lt_succ M)

@[simp, grind =]
theorem accumulatedFIM_succ {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (i : Fin M) :
    accumulatedFIM w H R i.succ =
      accumulatedFIM w H R i.castSucc + stageFIMIncrement (w i) (H i) (R i) := by
  rcases i with ⟨k, hk⟩
  simp [accumulatedFIM, Fin.succ, Fin.castSucc]

theorem accumulatedFIM_mk_succ {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (k : ℕ) (hk : k + 1 ≤ M) :
    accumulatedFIM w H R ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
      accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ +
        stageFIMIncrement (w ⟨k, hk⟩) (H ⟨k, hk⟩) (R ⟨k, hk⟩) := by
  simpa [Fin.succ, Fin.castSucc] using accumulatedFIM_succ w H R ⟨k, hk⟩

/-- Explicit prefix-sum formula for `accumulatedFIM`. -/
theorem accumulatedFIM_eq_sum {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (k : Fin (M + 1)) :
    accumulatedFIM w H R k =
      ∑ j : Fin k.1,
        stageFIMIncrement (w (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j))
          (H (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j))
          (R (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j)) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k + 1 ≤ M := Nat.lt_succ_iff.mp hk
    rw [accumulatedFIM_mk_succ w H R k hk', ih (Nat.lt_of_succ_lt hk), Fin.sum_univ_castSucc]
    congr 1

/-- Symmetry of `accumulatedFIM` at every stage whenever every noise covariance is positive
definite. -/
theorem isSymm_accumulatedFIM {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] (w : Fin M → d → ℝ) (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    {R : Fin M → d → Matrix ι_y ι_y ℝ} (hR : ∀ i j, (R i j).PosDef) (k : Fin (M + 1)) :
    (accumulatedFIM w H R k).IsSymm := by
  rw [accumulatedFIM_eq_sum]
  exact isSymm_finset_sum_lg Finset.univ _ fun j _ ↦ isSymm_stageFIMIncrement _ _ (hR _)

/-- Positive semidefiniteness of `accumulatedFIM` at every stage under nonnegative weights and
positive-definite noise covariances. -/
theorem posSemidef_accumulatedFIM {M : ℕ} {d ι_y ι_θ : Type*} [Fintype d] [Fintype ι_y]
    [DecidableEq ι_y] [Finite ι_θ] {w : Fin M → d → ℝ} (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    {R : Fin M → d → Matrix ι_y ι_y ℝ} (hw : ∀ i j, 0 ≤ w i j) (hR : ∀ i j, (R i j).PosDef)
    (k : Fin (M + 1)) : (accumulatedFIM w H R k).PosSemidef := by
  rw [accumulatedFIM_eq_sum]
  exact Matrix.posSemidef_sum Finset.univ fun j _ ↦ posSemidef_stageFIMIncrement _ (hw _) (hR _)

/-- Extended-real multi-stage Gaussian tilting surrogate objective
$J_{\mathrm{tilt}} = \sum_{i=1}^M I(q_{i-1}, \kappa_i)$. -/
def tiltSurrogateObjective {M : ℕ} {ι_θ Ω_obs : Type*} [Fintype ι_θ] [DecidableEq ι_θ]
    [MeasurableSpace Ω_obs] (p₀ : Measure (EuclideanSpace ℝ ι_θ))
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_acc : Fin (M + 1) → Matrix ι_θ ι_θ ℝ)
    (κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) Ω_obs) : ℝ≥0∞ :=
  ∑ i : Fin M, channelMutualInfo (tiltedMeasure p₀ θ_ref (F_acc i.castSucc)) (κ i)

/-- Definitional unfolding of `tiltSurrogateObjective`. -/
theorem tiltSurrogateObjective_def {M : ℕ} {ι_θ Ω_obs : Type*} [Fintype ι_θ] [DecidableEq ι_θ]
    [MeasurableSpace Ω_obs] (p₀ : Measure (EuclideanSpace ℝ ι_θ))
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_acc : Fin (M + 1) → Matrix ι_θ ι_θ ℝ)
    (κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) Ω_obs) :
    tiltSurrogateObjective p₀ θ_ref F_acc κ =
      ∑ i : Fin M, channelMutualInfo (tiltedMeasure p₀ θ_ref (F_acc i.castSucc)) (κ i) := by rfl

/-- Real-valued multi-stage Gaussian tilting surrogate objective
$\sum_{i=1}^M I(q_{i-1}, \kappa_i).\mathrm{toReal}$. -/
def tiltSurrogateObjectiveReal {M : ℕ} {ι_θ Ω_obs : Type*} [Fintype ι_θ] [DecidableEq ι_θ]
    [MeasurableSpace Ω_obs] (p₀ : Measure (EuclideanSpace ℝ ι_θ))
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_acc : Fin (M + 1) → Matrix ι_θ ι_θ ℝ)
    (κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) Ω_obs) : ℝ :=
  ∑ i : Fin M, (channelMutualInfo (tiltedMeasure p₀ θ_ref (F_acc i.castSucc)) (κ i)).toReal

/-- Definitional unfolding of `tiltSurrogateObjectiveReal`. -/
theorem tiltSurrogateObjectiveReal_def {M : ℕ} {ι_θ Ω_obs : Type*} [Fintype ι_θ] [DecidableEq ι_θ]
    [MeasurableSpace Ω_obs] (p₀ : Measure (EuclideanSpace ℝ ι_θ))
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_acc : Fin (M + 1) → Matrix ι_θ ι_θ ℝ)
    (κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) Ω_obs) :
    tiltSurrogateObjectiveReal p₀ θ_ref F_acc κ =
      ∑ i : Fin M, (channelMutualInfo (tiltedMeasure p₀ θ_ref (F_acc i.castSucc)) (κ i)).toReal :=
  by rfl

theorem tiltSurrogateObjectiveReal_nonneg {M : ℕ} {ι_θ Ω_obs : Type*} [Fintype ι_θ]
    [DecidableEq ι_θ] [MeasurableSpace Ω_obs] (p₀ : Measure (EuclideanSpace ℝ ι_θ))
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_acc : Fin (M + 1) → Matrix ι_θ ι_θ ℝ)
    (κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) Ω_obs) :
    0 ≤ tiltSurrogateObjectiveReal p₀ θ_ref F_acc κ :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Helper deriving relaxed interval bounds $w_j \in [0, 1]$ from binary weights
$w_j \in \{0, 1\}$. -/
theorem mem_Icc_of_binary {d : Type*} {w : d → ℝ} (hw : ∀ j, w j = 0 ∨ w j = 1) :
    ∀ j, w j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
  rcases hw j with h | h <;> simp [h]

end DiscreteFIMAndTilting

/-! ### Section 2: Linear-Gaussian stage observation kernels and log-marginal bridge -/

section LinearGaussianKernels

variable {d ι_θ ι_y : Type*} [Fintype ι_θ] [DecidableEq ι_θ] [Fintype ι_y] [DecidableEq ι_y]

/-- Single-sensor linear-Gaussian observation kernel
$\theta \mapsto \mathcal{N}(H_d \theta + b_d, R_d)$. -/
def lgSensorKernel (H_d : Matrix ι_y ι_θ ℝ) (b_d : EuclideanSpace ℝ ι_y)
    (R_d : Matrix ι_y ι_y ℝ) : Kernel (EuclideanSpace ℝ ι_θ) (EuclideanSpace ℝ ι_y) :=
  additiveNoiseKernel (g := fun θ : EuclideanSpace ℝ ι_θ ↦ H_d.toEuclideanLin θ + b_d)
    (H_d.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
    (multivariateGaussian (0 : EuclideanSpace ℝ ι_y) R_d)

/-- Definitional unfolding of `lgSensorKernel`. -/
theorem lgSensorKernel_def (H_d : Matrix ι_y ι_θ ℝ) (b_d : EuclideanSpace ℝ ι_y)
    (R_d : Matrix ι_y ι_y ℝ) :
    lgSensorKernel H_d b_d R_d =
      additiveNoiseKernel (g := fun θ : EuclideanSpace ℝ ι_θ ↦ H_d.toEuclideanLin θ + b_d)
        (H_d.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
        (multivariateGaussian (0 : EuclideanSpace ℝ ι_y) R_d) := by rfl

instance isMarkovKernel_lgSensorKernel (H_d : Matrix ι_y ι_θ ℝ) (b_d : EuclideanSpace ℝ ι_y)
    (R_d : Matrix ι_y ι_y ℝ) : IsMarkovKernel (lgSensorKernel H_d b_d R_d) := by
  rw [lgSensorKernel_def]; infer_instance

/-- When $R_d$ is positive semidefinite, `lgSensorKernel H_d b_d R_d θ` equals
$\mathcal{N}(H_d \theta + b_d, R_d)$. -/
theorem lgSensorKernel_apply (H_d : Matrix ι_y ι_θ ℝ) (b_d : EuclideanSpace ℝ ι_y)
    {R_d : Matrix ι_y ι_y ℝ} (hR : R_d.PosSemidef) (θ : EuclideanSpace ℝ ι_θ) :
    lgSensorKernel H_d b_d R_d θ = multivariateGaussian (H_d.toEuclideanLin θ + b_d) R_d := by
  rw [lgSensorKernel_def, additiveNoiseKernel_apply]
  have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι_y) hR
    (H_d.toEuclideanLin θ + b_d) 1
  simpa only [one_smul, one_pow, add_zero] using hm

/-- Multi-sensor linear-Gaussian stage observation kernel on the cemetery product space
$d \to \mathrm{SensorObs}(\mathbb{R}^{\iota_y})$. -/
def lgStageObsKernel [Fintype d] [DecidableEq d] (H_i : d → Matrix ι_y ι_θ ℝ)
    (b_i : d → EuclideanSpace ℝ ι_y) (R_i : d → Matrix ι_y ι_y ℝ) (w_i : d → ℝ)
    (hw_i : ∀ j, w_i j ∈ Icc (0 : ℝ) 1) :
    Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
  stageObsKernel (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j)) w_i hw_i

/-- Definitional unfolding of `lgStageObsKernel`. -/
theorem lgStageObsKernel_def [Fintype d] [DecidableEq d] (H_i : d → Matrix ι_y ι_θ ℝ)
    (b_i : d → EuclideanSpace ℝ ι_y) (R_i : d → Matrix ι_y ι_y ℝ) (w_i : d → ℝ)
    (hw_i : ∀ j, w_i j ∈ Icc (0 : ℝ) 1) :
    lgStageObsKernel H_i b_i R_i w_i hw_i =
      stageObsKernel (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j)) w_i hw_i := by rfl

instance isMarkovKernel_lgStageObsKernel [Fintype d] [DecidableEq d] (H_i : d → Matrix ι_y ι_θ ℝ)
    (b_i : d → EuclideanSpace ℝ ι_y) (R_i : d → Matrix ι_y ι_y ℝ) (w_i : d → ℝ)
    (hw_i : ∀ j, w_i j ∈ Icc (0 : ℝ) 1) :
    IsMarkovKernel (lgStageObsKernel H_i b_i R_i w_i hw_i) := by
  rw [lgStageObsKernel_def]; infer_instance

/-- Active-sensor linear-Gaussian product observation kernel on $D \to \mathbb{R}^{\iota_y}$. -/
def lgActiveKernel {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ) :
    Kernel (EuclideanSpace ℝ ι_θ) (D → EuclideanSpace ℝ ι_y) :=
  kernelPi fun j ↦ lgSensorKernel (H' j) (b' j) (R' j)

/-- Definitional unfolding of `lgActiveKernel`. -/
theorem lgActiveKernel_def {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ) :
    lgActiveKernel H' b' R' = kernelPi fun j ↦ lgSensorKernel (H' j) (b' j) (R' j) := by rfl

instance isMarkovKernel_lgActiveKernel {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ) :
    IsMarkovKernel (lgActiveKernel H' b' R') := by
  rw [lgActiveKernel_def]; infer_instance

/-- When every $R'_j$ is positive semidefinite, `lgActiveKernel H' b' R' θ` equals
`lgObsMeasure H' b' R' θ`. -/
theorem lgActiveKernel_apply {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ}
    (hR : ∀ j : D, (R' j).PosSemidef) (θ : EuclideanSpace ℝ ι_θ) :
    lgActiveKernel H' b' R' θ = lgObsMeasure H' b' R' θ := by
  rw [lgActiveKernel_def, kernelPi_apply, lgObsMeasure_def]
  exact congrArg Measure.pi (funext fun j ↦ lgSensorKernel_apply (H' j) (b' j) (hR j) θ)

section ActiveEmbed

variable {d' ι_y' : Type*}

/-- Measurable embedding of active-sensor observations into the cemetery stage space. -/
def embedActive {w_i : d' → ℝ} [DecidablePred fun j : d' ↦ w_i j = 1]
    (y : {j : d' // w_i j = 1} → EuclideanSpace ℝ ι_y') :
    d' → SensorObs (EuclideanSpace ℝ ι_y') :=
  fun j ↦ if hj : w_i j = 1 then Sum.inl (y ⟨j, hj⟩) else cemeteryObs

/-- Measurable left inverse projecting cemetery stage observations onto active sensors. -/
def projActive {w_i : d' → ℝ} (z : d' → SensorObs (EuclideanSpace ℝ ι_y')) :
    {j : d' // w_i j = 1} → EuclideanSpace ℝ ι_y' :=
  fun j ↦ Sum.elim id (fun _ ↦ 0) (z j.1)

@[simp, grind =]
theorem projActive_apply {w_i : d' → ℝ} (z : d' → SensorObs (EuclideanSpace ℝ ι_y'))
    (j : {j : d' // w_i j = 1}) :
    projActive z j = Sum.elim id (fun _ ↦ 0) (z j.1) := by rfl

@[fun_prop]
theorem measurable_embedActive {w_i : d' → ℝ} [DecidablePred fun j : d' ↦ w_i j = 1] :
    Measurable (embedActive (ι_y' := ι_y') (w_i := w_i)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [embedActive]
  split_ifs with hj
  · exact measurable_inl.comp (measurable_pi_apply (⟨j, hj⟩ : {k : d' // w_i k = 1}))
  · exact measurable_const

@[fun_prop]
theorem measurable_projActive {w_i : d' → ℝ} :
    Measurable (projActive (ι_y' := ι_y') (w_i := w_i)) :=
  measurable_pi_iff.mpr fun j ↦
    (measurable_id.sumElim measurable_const).comp (measurable_pi_apply j.1)

theorem projActive_comp_embedActive {w_i : d' → ℝ} [DecidablePred fun j : d' ↦ w_i j = 1] :
    (projActive (ι_y' := ι_y') (w_i := w_i)) ∘ (embedActive (ι_y' := ι_y') (w_i := w_i)) = id := by
  ext y j : 2; simp [projActive, embedActive, j.2]

end ActiveEmbed

/-- Under binary sensor weights $w_j \in \{0, 1\}$, `lgStageObsKernel` is the pushforward of
`lgActiveKernel` along `embedActive`. -/
theorem lgStageObsKernel_eq_map_embedActive [Fintype d] [DecidableEq d]
    (H_i : d → Matrix ι_y ι_θ ℝ) (b_i : d → EuclideanSpace ℝ ι_y) (R_i : d → Matrix ι_y ι_y ℝ)
    (w_i : d → ℝ) (hw_bin : ∀ j, w_i j = 0 ∨ w_i j = 1)
    [DecidablePred fun j : d ↦ w_i j = 1]
    (hw_i : ∀ j, w_i j ∈ Icc (0 : ℝ) 1 := mem_Icc_of_binary hw_bin) :
    lgStageObsKernel H_i b_i R_i w_i hw_i =
      (lgActiveKernel (fun j : {j : d // w_i j = 1} ↦ H_i j.1)
        (fun j : {j : d // w_i j = 1} ↦ b_i j.1)
        (fun j : {j : d // w_i j = 1} ↦ R_i j.1)).map
        (embedActive (ι_y' := ι_y) (w_i := w_i)) := by
  let b : d → Bool := fun j ↦ decide (w_i j = 1)
  have hw_eq : w_i = fun j ↦ if b j then (1 : ℝ) else 0 := by
    ext j; rcases hw_bin j with h | h <;> simp [b, h]
  refine Kernel.ext fun θ ↦ ?_
  rw [lgStageObsKernel_def, Kernel.map_apply _ measurable_embedActive, lgActiveKernel_def,
    kernelPi_apply]
  have hstage : stageObsKernel (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j)) w_i hw_i θ =
      configStageKernel (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j)) b θ := by
    have h1 := DFunLike.congr_fun
      (stageObsKernel_boolIndicator (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j)) b) θ
    have h2 : stageObsKernel (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j)) w_i hw_i =
        stageObsKernel (fun j ↦ lgSensorKernel (H_i j) (b_i j) (R_i j))
          (fun j ↦ if b j then (1 : ℝ) else 0)
          (fun j ↦ by cases b j <;> simp) := by
      congr 1
    rw [h2]; exact h1
  rw [hstage, configStageKernel_apply]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply measurable_embedActive (MeasurableSet.univ_pi hs)]
  by_cases hall : ∀ j : d, w_i j ≠ 1 → (cemeteryObs : SensorObs (EuclideanSpace ℝ ι_y)) ∈ s j
  · have hpre : embedActive (ι_y' := ι_y) (w_i := w_i) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun j : {j : d // w_i j = 1} ↦ Sum.inl ⁻¹' s j.1) := by
      ext y; simp only [mem_preimage, mem_univ_pi, embedActive]
      refine ⟨fun hy j ↦ by simpa [j.2] using hy j.1, fun hy j ↦ ?_⟩
      by_cases hj : w_i j = 1
      · simp only [dite_eq_left hj]; exact hy ⟨j, hj⟩
      · simp only [dite_eq_right hj]; exact hall j hj
    rw [hpre, Measure.pi_pi,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : d ↦ w_i j = 1)]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : d ↦ ¬ w_i j = 1),
        sensorActivationKernel (lgSensorKernel (H_i j) (b_i j) (R_i j)) (b j) θ (s j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hj' : w_i j ≠ 1 := (Finset.mem_filter.mp hj).2
        have hbf : b j = false := by simp [b, hj']
        rw [hbf, sensorActivationKernel_false, Kernel.const_apply, Measure.dirac_apply' _ (hs j)]
        simpa using indicator_of_mem (hall j hj')
          (1 : SensorObs (EuclideanSpace ℝ ι_y) → ℝ≥0∞)
    rw [h2, mul_one,
      Finset.prod_subtype (Finset.univ.filter (fun j : d ↦ w_i j = 1))
        (p := fun j : d ↦ w_i j = 1) (fun j ↦ by simp)
        (fun j ↦ sensorActivationKernel (lgSensorKernel (H_i j) (b_i j) (R_i j)) (b j) θ (s j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hbt : b j.1 = true := by simp [b, j.2]
    rw [hbt, sensorActivationKernel_true, Kernel.map_apply' _ measurable_inl θ (hs j.1)]
  · push Not at hall; obtain ⟨j₀, hj₀, hnot⟩ := hall
    have hpre : embedActive (ι_y' := ι_y) (w_i := w_i) ⁻¹' (Set.univ.pi s) = ∅ := by
      ext y; simp only [mem_preimage, mem_univ_pi, mem_empty_iff_false, iff_false, not_forall,
        embedActive]
      exact ⟨j₀, by simpa [hj₀] using hnot⟩
    rw [hpre, measure_empty]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have hbf : b j₀ = false := by simp [b, hj₀]
    rw [hbf, sensorActivationKernel_false, Kernel.const_apply, Measure.dirac_apply' _ (hs j₀)]
    simpa using indicator_of_notMem hnot (1 : SensorObs (EuclideanSpace ℝ ι_y) → ℝ≥0∞)

/-- Under binary weights $w_j \in \{0, 1\}$, `channelMutualInfo` on `lgStageObsKernel` equals
`channelMutualInfo` on `lgActiveKernel`. -/
theorem channelMutualInfo_lgStageObsKernel_eq_lgActiveKernel [Fintype d] [DecidableEq d]
    (q : Measure (EuclideanSpace ℝ ι_θ)) [IsProbabilityMeasure q]
    (H_i : d → Matrix ι_y ι_θ ℝ) (b_i : d → EuclideanSpace ℝ ι_y) (R_i : d → Matrix ι_y ι_y ℝ)
    (w_i : d → ℝ) (hw_bin : ∀ j, w_i j = 0 ∨ w_i j = 1)
    [DecidablePred fun j : d ↦ w_i j = 1]
    (hw_i : ∀ j, w_i j ∈ Icc (0 : ℝ) 1 := mem_Icc_of_binary hw_bin) :
    channelMutualInfo q (lgStageObsKernel H_i b_i R_i w_i hw_i) =
      channelMutualInfo q (lgActiveKernel (fun j : {j : d // w_i j = 1} ↦ H_i j.1)
        (fun j : {j : d // w_i j = 1} ↦ b_i j.1)
        (fun j : {j : d // w_i j = 1} ↦ R_i j.1)) := by
  let κ_act := lgActiveKernel (fun j : {j : d // w_i j = 1} ↦ H_i j.1)
    (fun j : {j : d // w_i j = 1} ↦ b_i j.1) (fun j : {j : d // w_i j = 1} ↦ R_i j.1)
  have hmap := lgStageObsKernel_eq_map_embedActive H_i b_i R_i w_i hw_bin hw_i
  have _ : IsMarkovKernel (κ_act.map (embedActive (ι_y' := ι_y) (w_i := w_i))) := by
    rw [← hmap]; infer_instance
  rw [hmap]
  refine le_antisymm ?_ ?_
  · simpa only [eigObjective_def] using eigObjective_map_le q κ_act measurable_embedActive
  · have hcomp : (κ_act.map (embedActive (ι_y' := ι_y) (w_i := w_i))).map
        (projActive (ι_y' := ι_y) (w_i := w_i)) = κ_act := by
      rw [← Kernel.map_comp_right _ measurable_embedActive measurable_projActive,
        projActive_comp_embedActive, Kernel.map_id]
    have hle := eigObjective_map_le q (κ_act.map (embedActive (ι_y' := ι_y) (w_i := w_i)))
      (measurable_projActive (ι_y' := ι_y) (w_i := w_i))
    simpa only [eigObjective_def, hcomp] using hle

omit [Fintype ι_θ] [DecidableEq ι_θ] in
/-- Under binary weights $w_j \in \{0, 1\}$, `stageFIMIncrement w_i H_i R_i` equals the active
sensor sum $\sum_{j : w_j = 1} H_j^\top R_j^{-1} H_j$. -/
theorem stageFIMIncrement_eq_sum_active [Fintype d] (w_i : d → ℝ)
    (hw_bin : ∀ j, w_i j = 0 ∨ w_i j = 1) [DecidablePred fun j : d ↦ w_i j = 1]
    (H_i : d → Matrix ι_y ι_θ ℝ) (R_i : d → Matrix ι_y ι_y ℝ) :
    stageFIMIncrement w_i H_i R_i =
      ∑ j : {j : d // w_i j = 1}, (H_i j.1).transpose * (R_i j.1)⁻¹ * H_i j.1 := by
  rw [stageFIMIncrement_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : d ↦ w_i j = 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : d ↦ ¬ w_i j = 1),
      w_i j • ((H_i j).transpose * (R_i j)⁻¹ * H_i j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(hw_bin j).resolve_right (Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero,
    Finset.sum_subtype (Finset.univ.filter (fun j : d ↦ w_i j = 1))
      (p := fun j : d ↦ w_i j = 1) (fun j ↦ by simp)
      (fun j ↦ w_i j • ((H_i j).transpose * (R_i j)⁻¹ * H_i j))]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

/-- Density representation of `lgObsMeasure H' b' R' θ` with respect to Lebesgue volume. -/
theorem lgObsMeasure_eq_withDensity {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (θ : EuclideanSpace ℝ ι_θ) :
    lgObsMeasure H' b' R' θ =
      (volume : Measure (D → EuclideanSpace ℝ ι_y)).withDensity
        (fun y ↦ ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y)) := by
  rw [lgObsMeasure_def]
  have hfac : ∀ j : D,
      multivariateGaussian ((H' j).toEuclideanLin θ + b' j) (R' j) =
        (volume : Measure (EuclideanSpace ℝ ι_y)).withDensity
          (TauCeti.Probability.multivariateGaussianPDF ((H' j).toEuclideanLin θ + b' j) (R' j)) :=
    fun j ↦ TauCeti.Probability.multivariateGaussian_eq_withDensity (hR j) _
  have hsf : ∀ j : D, SigmaFinite ((volume : Measure (EuclideanSpace ℝ ι_y)).withDensity
      (TauCeti.Probability.multivariateGaussianPDF ((H' j).toEuclideanLin θ + b' j) (R' j))) :=
    fun j ↦ by rw [← hfac j]; infer_instance
  simp_rw [hfac]
  rw [TauCeti.pi_withDensity (fun _ : D ↦ (volume : Measure (EuclideanSpace ℝ ι_y)))
    (fun j ↦ TauCeti.Probability.measurable_multivariateGaussianPDF _ _)]
  congr 1; ext y
  rw [lgLikelihoodReal_def,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [TauCeti.Probability.multivariateGaussianPDF_def]

/-- Density representation of `(lgActiveKernel H' b' R') ∘ₘ q` with respect to Lebesgue volume. -/
theorem lgActiveKernel_comp_eq_withDensity {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (q : Measure (EuclideanSpace ℝ ι_θ)) [IsProbabilityMeasure q] :
    (lgActiveKernel H' b' R') ∘ₘ q =
      (volume : Measure (D → EuclideanSpace ℝ ι_y)).withDensity
        (fun y ↦ ENNReal.ofReal (lgMarginalDensity H' b' R' q y)) := by
  ext s hs
  rw [Measure.bind_apply hs (lgActiveKernel H' b' R').aemeasurable, withDensity_apply _ hs]
  have hker : ∀ θ : EuclideanSpace ℝ ι_θ,
      lgActiveKernel H' b' R' θ s =
        ∫⁻ y in s, ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y) ∂volume := fun θ ↦ by
    rw [lgActiveKernel_apply H' b' (fun j ↦ (hR j).posSemidef) θ,
      lgObsMeasure_eq_withDensity H' b' hR θ, withDensity_apply _ hs]
  simp_rw [hker]
  rw [lintegral_lintegral_swap
    (continuous_lgLikelihoodReal_uncurry H' b' R').measurable.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [lgMarginalDensity_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_lgLikelihoodReal H' b' hR q y)
    (.of_forall fun θ ↦ (lgLikelihoodReal_pos hR H' b' θ y).le)]

/-- For any probability measure $q$, `lgMarginalDensity H' b' R' q` is strictly positive everywhere
and satisfies a quadratic log-bound `|log m(y)| ≤ C (1 + ‖y‖²)`. -/
private theorem exists_abs_log_lgMarginalDensity_le_of_prob {D : Type*} [Fintype D]
    (H' : D → Matrix ι_y ι_θ ℝ) (b' : D → EuclideanSpace ℝ ι_y)
    {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (q : Measure (EuclideanSpace ℝ ι_θ)) [IsProbabilityMeasure q] :
    (∀ y, 0 < lgMarginalDensity H' b' R' q y) ∧
    ∃ C > 0, ∀ y : D → EuclideanSpace ℝ ι_y,
      |Real.log (lgMarginalDensity H' b' R' q y)| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨A, hA, hlow⟩ := lgLikelihoodReal_ge_const_exp hR H' b'
  have hball_pos : ∃ r : ℕ, 0 < q.real (Metric.closedBall (0 : EuclideanSpace ℝ ι_θ) r) := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ r : ℕ, q (Metric.closedBall (0 : EuclideanSpace ℝ ι_θ) r) = 0 := fun r ↦ by
      have hle0 : q.real (Metric.closedBall (0 : EuclideanSpace ℝ ι_θ) r) = 0 :=
        le_antisymm (hnone r) measureReal_nonneg
      rwa [measureReal_eq_zero_iff] at hle0
    have huniv : (⋃ r : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ ι_θ) r) = Set.univ := by
      ext x; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖x‖
    have hq_univ : q Set.univ = 0 := by rw [← huniv]; exact measure_iUnion_null hzero
    simp [measure_univ] at hq_univ
  obtain ⟨r, hr⟩ := hball_pos
  set c := lgConstFactor R'; have hc : 0 < c := lgConstFactor_pos hR
  let S_r : Set (EuclideanSpace ℝ ι_θ) := Metric.closedBall 0 r
  set α : ℝ := q.real S_r; have hα : 0 < α := hr
  set Clog : ℝ := |Real.log c| + |Real.log (α * c)| + A * (1 + (r : ℝ) ^ 2) + 1
  have hconst_low : ∀ y : D → EuclideanSpace ℝ ι_y,
      α * (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2))) ≤
        lgMarginalDensity H' b' R' q y := fun y ↦ by
    have hint_y := integrable_lgLikelihoodReal H' b' hR q y
    rw [lgMarginalDensity_def]
    calc α * (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2)))
        = ∫ _ in S_r, (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2))) ∂q := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ θ' in S_r, lgLikelihoodReal H' b' R' θ' y ∂q :=
            setIntegral_mono_on (integrable_const _).integrableOn hint_y.integrableOn
              measurableSet_closedBall fun θ' hθ' ↦ by
              have hθr : ‖θ'‖ ≤ (r : ℝ) := by
                simpa only [S_r, Metric.mem_closedBall, dist_zero_right] using hθ'
              have hsq : ‖θ'‖ ^ 2 ≤ (r : ℝ) ^ 2 := by gcongr
              exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hc.le).trans
                (hlow θ' y)
      _ ≤ ∫ θ', lgLikelihoodReal H' b' R' θ' y ∂q :=
            setIntegral_le_integral hint_y (ae_of_all _ fun θ' ↦
              (lgLikelihoodReal_pos hR H' b' θ' y).le)
  have hm_pos : ∀ y, 0 < lgMarginalDensity H' b' R' q y := fun y ↦
    (mul_pos hα (mul_pos hc (Real.exp_pos _))).trans_le (hconst_low y)
  refine ⟨hm_pos, Clog, by positivity, fun y ↦ ?_⟩
  have hupper : lgMarginalDensity H' b' R' q y ≤ c := by
    rw [lgMarginalDensity_def]
    calc ∫ θ', lgLikelihoodReal H' b' R' θ' y ∂q
        ≤ ∫ _, c ∂q := integral_mono (integrable_lgLikelihoodReal H' b' hR q y) (integrable_const _)
            fun θ' ↦ lgLikelihoodReal_le_const hR H' b' θ' y
      _ = c := by simp
  have hlog_low : Real.log (α * c) - A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2) ≤
      Real.log (lgMarginalDensity H' b' R' q y) := by
    have h1 := Real.log_le_log (mul_pos hα (mul_pos hc (Real.exp_pos _))) (hconst_low y)
    rw [show α * (c * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2))) =
        (α * c) * Real.exp (-A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2)) by ring,
      Real.log_mul (mul_pos hα hc).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hlog_up : Real.log (lgMarginalDensity H' b' R' q y) ≤ Real.log c :=
    Real.log_le_log (hm_pos y) hupper
  have habs : |Real.log (lgMarginalDensity H' b' R' q y)| ≤
      |Real.log c| + |Real.log (α * c)| + A * (1 + ‖y‖ ^ 2 + (r : ℝ) ^ 2) :=
    abs_le.2 ⟨by linarith [neg_abs_le (Real.log (α * c)), abs_nonneg (Real.log c)],
      hlog_up.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_abs_self _)
        (abs_nonneg _)) (by positivity))⟩
  have hy0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have hr0 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
  exact habs.trans (by
    dsimp only [Clog]
    nlinarith [mul_nonneg hA.le (mul_nonneg hy0 hr0), abs_nonneg (Real.log c),
      abs_nonneg (Real.log (α * c))])

/-- Continuity of `lgExpectedNegLogMarginal H' b' R' q` for any probability measure $q$ and
positive-definite noise covariances $R'$. -/
theorem continuous_lgExpectedNegLogMarginal {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (q : Measure (EuclideanSpace ℝ ι_θ)) [IsProbabilityMeasure q] :
    Continuous (lgExpectedNegLogMarginal H' b' R' q) := by
  obtain ⟨hm_pos, Clog, hClog, hlog_bd⟩ := exists_abs_log_lgMarginalDensity_le_of_prob H' b' hR q
  let μ₀ : Measure (D → EuclideanSpace ℝ ι_y) :=
    Measure.pi fun j : D ↦ multivariateGaussian (0 : EuclideanSpace ℝ ι_y) (R' j)
  have hμ₀_int : Integrable (fun z : D → EuclideanSpace ℝ ι_y ↦ ‖z‖ ^ 2) μ₀ :=
    integrable_norm_sq_lgObsMeasure_zero R'
  let logm : (D → EuclideanSpace ℝ ι_y) → ℝ := fun y ↦ Real.log (lgMarginalDensity H' b' R' q y)
  have hlogm_cont : Continuous logm :=
    (continuous_lgMarginalDensity H' b' hR q).log fun y ↦ (hm_pos y).ne'
  have hshift_eq : ∀ θ : EuclideanSpace ℝ ι_θ,
      lgExpectedNegLogMarginal H' b' R' q θ =
        -∫ z, logm (fun j ↦ (H' j).toEuclideanLin θ + b' j + z j) ∂μ₀ := fun θ ↦ by
    have hshift_meas : Measurable (fun z : D → EuclideanSpace ℝ ι_y ↦
        fun j ↦ (H' j).toEuclideanLin θ + b' j + z j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
    rw [lgExpectedNegLogMarginal_def,
      lgObsMeasure_eq_map_add H' b' R' (fun j ↦ (hR j).posSemidef) θ,
      integral_map hshift_meas.aemeasurable hlogm_cont.aestronglyMeasurable]
  rw [show lgExpectedNegLogMarginal H' b' R' q = fun θ ↦
      -∫ z, logm (fun j ↦ (H' j).toEuclideanLin θ + b' j + z j) ∂μ₀ from funext hshift_eq]
  refine Continuous.neg (continuous_iff_continuousAt.2 fun θ₀ ↦ ?_)
  let R_b : ℝ := ‖θ₀‖ + 1
  let Hmax : ℝ := ∑ j : D, ‖(H' j).toEuclideanLin.toContinuousLinearMap‖
  let bmax : ℝ := ∑ j : D, ‖b' j‖
  let M_b : ℝ := Hmax * R_b + bmax
  have hR_b : 0 ≤ R_b := by positivity
  have hM_b : 0 ≤ M_b := by positivity
  let bound : (D → EuclideanSpace ℝ ι_y) → ℝ := fun z ↦ Clog * ((1 + 2 * M_b ^ 2) + 2 * ‖z‖ ^ 2)
  have hdom_int : Integrable bound μ₀ :=
    ((integrable_const (1 + 2 * M_b ^ 2)).add (hμ₀_int.const_mul 2)).const_mul Clog
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable
      (fun z ↦ logm (fun j ↦ (H' j).toEuclideanLin θ + b' j + z j)) μ₀ :=
    Eventually.of_forall fun θ ↦
      (hlogm_cont.comp (continuous_pi fun j ↦
        continuous_const.add (continuous_apply j))).aestronglyMeasurable
  have hF_bound : ∀ᶠ θ in 𝓝 θ₀, ∀ᵐ z ∂μ₀,
      ‖logm (fun j ↦ (H' j).toEuclideanLin θ + b' j + z j)‖ ≤ bound z := by
    filter_upwards [Metric.ball_mem_nhds θ₀ zero_lt_one] with θ hθ
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    have hd : ‖θ - θ₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hθ
    have hθnorm : ‖θ‖ ≤ R_b := by
      have h1 : ‖θ‖ ≤ ‖θ - θ₀‖ + ‖θ₀‖ := by simpa [sub_add_cancel] using norm_add_le (θ - θ₀) θ₀
      linarith
    have hshift_j : ∀ j : D, ‖(H' j).toEuclideanLin θ + b' j‖ ≤ M_b := fun j ↦ by
      have h1 : ‖(H' j).toEuclideanLin θ + b' j‖ ≤
          ‖(H' j).toEuclideanLin.toContinuousLinearMap‖ * ‖θ‖ + ‖b' j‖ :=
        (norm_add_le _ _).trans (by
          gcongr; exact (H' j).toEuclideanLin.toContinuousLinearMap.le_opNorm θ)
      have hHle : ‖(H' j).toEuclideanLin.toContinuousLinearMap‖ ≤ Hmax :=
        Finset.single_le_sum (fun (j' : D) _ ↦
          norm_nonneg ((H' j').toEuclideanLin.toContinuousLinearMap)) (Finset.mem_univ j)
      have hble : ‖b' j‖ ≤ bmax :=
        Finset.single_le_sum (fun (j' : D) _ ↦ norm_nonneg (b' j')) (Finset.mem_univ j)
      have hH0 : 0 ≤ ‖(H' j).toEuclideanLin.toContinuousLinearMap‖ := norm_nonneg _
      have hHmax0 : 0 ≤ Hmax := hH0.trans hHle
      exact h1.trans (by dsimp only [M_b]; nlinarith [norm_nonneg θ])
    have hpi : ‖fun j : D ↦ (H' j).toEuclideanLin θ + b' j‖ ≤ M_b :=
      (pi_norm_le_iff_of_nonneg hM_b).2 hshift_j
    have hnorm_sum : ‖fun j : D ↦ (H' j).toEuclideanLin θ + b' j + z j‖ ≤ M_b + ‖z‖ :=
      (norm_add_le (fun j ↦ (H' j).toEuclideanLin θ + b' j) z).trans (by linarith)
    have hsq : ‖fun j : D ↦ (H' j).toEuclideanLin θ + b' j + z j‖ ^ 2 ≤
        2 * M_b ^ 2 + 2 * ‖z‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      nlinarith [sq_nonneg (M_b - ‖z‖)]
    exact (hlog_bd _).trans (mul_le_mul_of_nonneg_left (by linarith) hClog.le)
  have hF_cont : ∀ᵐ z ∂μ₀, ContinuousAt
      (fun θ ↦ logm (fun j ↦ (H' j).toEuclideanLin θ + b' j + z j)) θ₀ :=
    ae_of_all _ fun z ↦
      (hlogm_cont.comp (continuous_pi fun j ↦
        ((H' j).toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).add
          continuous_const)).continuousAt
  exact continuousAt_of_dominated hF_meas hF_bound hdom_int hF_cont

/-- Pointwise KL-to-log-density bridge for `lgObsMeasure H' b' R' θ` against
`(lgActiveKernel H' b' R') ∘ₘ q`. -/
private theorem klDiv_lgObsMeasure_eq_ofReal {D : Type*} [Fintype D]
    (H' : D → Matrix ι_y ι_θ ℝ) (b' : D → EuclideanSpace ℝ ι_y)
    {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (q : Measure (EuclideanSpace ℝ ι_θ)) [IsProbabilityMeasure q]
    (θ : EuclideanSpace ℝ ι_θ) :
    klDiv (lgObsMeasure H' b' R' θ) ((lgActiveKernel H' b' R') ∘ₘ q) =
      ENNReal.ofReal (lgExpectedNegLogMarginal H' b' R' q θ -
        lgExpectedNegLogLikelihood H' b' R' θ) := by
  obtain ⟨hm_pos, Clog, _, hlog_bd⟩ := exists_abs_log_lgMarginalDensity_le_of_prob H' b' hR q
  let μ := lgObsMeasure H' b' R' θ
  let ν := (lgActiveKernel H' b' R') ∘ₘ q
  have hμ_dens : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y)) :=
    lgObsMeasure_eq_withDensity H' b' hR θ
  have hν_dens : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (lgMarginalDensity H' b' R' q y)) :=
    lgActiveKernel_comp_eq_withDensity H' b' hR q
  have hμ_meas : Measurable (fun y ↦ lgLikelihoodReal H' b' R' θ y) :=
    (continuous_lgLikelihoodReal_comp H' b' R' continuous_const continuous_id).measurable
  have hν_meas : Measurable (fun y ↦ lgMarginalDensity H' b' R' q y) :=
    (continuous_lgMarginalDensity H' b' hR q).measurable
  have hac_μvol : μ ≪ volume := by rw [hμ_dens]; exact withDensity_absolutelyContinuous _ _
  have hac_νvol : ν ≪ volume := by rw [hν_dens]; exact withDensity_absolutelyContinuous _ _
  have hac_volν : (volume : Measure (D → EuclideanSpace ℝ ι_y)) ≪ ν := by
    rw [hν_dens]
    exact absolutelyContinuous_withDensity_ofReal hν_meas.aemeasurable (.of_forall hm_pos)
  have hac_μν : μ ≪ ν := hac_μvol.trans hac_volν
  have hrn_μ : μ.rnDeriv volume =ᵐ[volume] fun y ↦
      ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y) := by
    rw [hμ_dens]; exact Measure.rnDeriv_withDensity _ hμ_meas.ennreal_ofReal
  have hrn_ν : ν.rnDeriv volume =ᵐ[volume] fun y ↦
      ENNReal.ofReal (lgMarginalDensity H' b' R' q y) := by
    rw [hν_dens]; exact Measure.rnDeriv_withDensity _ hν_meas.ennreal_ofReal
  have hdiv : μ.rnDeriv ν =ᵐ[volume] fun y ↦ μ.rnDeriv volume y / ν.rnDeriv volume y :=
    hac_volν.ae_le (Measure.rnDeriv_eq_div hac_μvol hac_νvol)
  have hllr_ae : llr μ ν =ᵐ[μ] fun y ↦
      Real.log (lgLikelihoodReal H' b' R' θ y) - Real.log (lgMarginalDensity H' b' R' q y) := by
    refine hac_μvol.ae_le ?_
    filter_upwards [hdiv, hrn_μ, hrn_ν] with y hy h1 h2
    have hp1 : 0 < lgLikelihoodReal H' b' R' θ y := lgLikelihoodReal_pos hR H' b' θ y
    have hp2 : 0 < lgMarginalDensity H' b' R' q y := hm_pos y
    rw [llr, hy, h1, h2, ENNReal.toReal_div, ENNReal.toReal_ofReal hp1.le,
      ENNReal.toReal_ofReal hp2.le, Real.log_div hp1.ne' hp2.ne']
  have hY_int : Integrable (fun y : D → EuclideanSpace ℝ ι_y ↦ ‖y‖ ^ 2) μ :=
    integrable_norm_sq_lgObsMeasure H' b' (fun j ↦ (hR j).posSemidef) θ
  have hlogm_int : Integrable (fun y ↦ Real.log (lgMarginalDensity H' b' R' q y)) μ := by
    refine (((integrable_const (1 : ℝ)).add hY_int).const_mul Clog).mono'
      ((continuous_lgMarginalDensity H' b' hR q).log fun y ↦ (hm_pos y).ne').aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hlog_bd y)
  have hlogl_int : Integrable (fun y ↦ Real.log (lgLikelihoodReal H' b' R' θ y)) μ := by
    obtain ⟨A, hA, hlow⟩ := lgLikelihoodReal_ge_const_exp hR H' b'
    set c := lgConstFactor R'; have hc : 0 < c := lgConstFactor_pos hR
    set Cl : ℝ := |Real.log c| + A * (1 + ‖θ‖ ^ 2) + 1
    refine (((integrable_const (1 : ℝ)).add hY_int).const_mul Cl).mono'
      ((continuous_lgLikelihoodReal_comp H' b' R' continuous_const continuous_id).log fun y ↦
        (lgLikelihoodReal_pos hR H' b' θ y).ne').aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have hlow' := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hlow θ y)
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlow'
    have hup' := Real.log_le_log (lgLikelihoodReal_pos hR H' b' θ y)
      (lgLikelihoodReal_le_const hR H' b' θ y)
    have habs : |Real.log (lgLikelihoodReal H' b' R' θ y)| ≤
        |Real.log c| + A * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) :=
      abs_le.2 ⟨by linarith [neg_abs_le (Real.log c)],
        hup'.trans (le_add_of_le_of_nonneg (le_abs_self _) (by positivity))⟩
    have hy0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    have hθ0 : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
    refine habs.trans ?_
    change |Real.log c| + A * (1 + ‖y‖ ^ 2 + ‖θ‖ ^ 2) ≤ Cl * (1 + ‖y‖ ^ 2)
    dsimp only [Cl]
    nlinarith [mul_nonneg hA.le (mul_nonneg hy0 hθ0), abs_nonneg (Real.log c)]
  have hllr_int : Integrable (llr μ ν) μ := (integrable_congr hllr_ae).2 (hlogl_int.sub hlogm_int)
  rw [klDiv_of_ac_of_integrable hac_μν hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_ae, integral_sub hlogl_int hlogm_int,
    lgExpectedNegLogMarginal_def, lgExpectedNegLogLikelihood_def]
  congr 1; ring

/-- **KL-to-expected-log-density bridge**: for any probability measure $q$ with finite second
moment and positive-definite sensor covariances $R'$, `channelMutualInfo q (lgActiveKernel ...)` is
finite and equals
`(∫ θ, lgExpectedNegLogMarginal H' b' R' q θ ∂q) - (∫ θ, lgExpectedNegLogLikelihood H' b' R' θ ∂q)`.
-/
theorem toReal_channelMutualInfo_lgActiveKernel_eq_sub {D : Type*} [Fintype D]
    (H' : D → Matrix ι_y ι_θ ℝ) (b' : D → EuclideanSpace ℝ ι_y)
    {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (q : Measure (EuclideanSpace ℝ ι_θ)) [IsProbabilityMeasure q]
    (hq : Integrable (fun θ : EuclideanSpace ℝ ι_θ ↦ ‖θ‖ ^ 2) q) :
    channelMutualInfo q (lgActiveKernel H' b' R') ≠ ∞ ∧
    (channelMutualInfo q (lgActiveKernel H' b' R')).toReal =
      (∫ θ, lgExpectedNegLogMarginal H' b' R' q θ ∂q) -
        (∫ θ, lgExpectedNegLogLikelihood H' b' R' θ ∂q) := by
  let g : EuclideanSpace ℝ ι_θ → ℝ := lgExpectedNegLogMarginal H' b' R' q
  let f : EuclideanSpace ℝ ι_θ → ℝ := lgExpectedNegLogLikelihood H' b' R'
  have hkl_pt : ∀ θ, klDiv (lgActiveKernel H' b' R' θ) ((lgActiveKernel H' b' R') ∘ₘ q) =
      ENNReal.ofReal (g θ - f θ) := fun θ ↦ by
    rw [lgActiveKernel_apply H' b' (fun j ↦ (hR j).posSemidef) θ]
    exact klDiv_lgObsMeasure_eq_ofReal H' b' hR q θ
  have hnn : ∀ θ, 0 ≤ g θ - f θ := fun θ ↦ by
    by_contra hlt; push Not at hlt
    have h0 : klDiv (lgActiveKernel H' b' R' θ) ((lgActiveKernel H' b' R') ∘ₘ q) = 0 := by
      rw [hkl_pt θ, ENNReal.ofReal_of_nonpos hlt.le]
    have heq := klDiv_eq_zero_iff.mp h0
    have hdens :
        (volume : Measure (D → EuclideanSpace ℝ ι_y)).withDensity
            (fun y ↦ ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y)) =
          (volume : Measure (D → EuclideanSpace ℝ ι_y)).withDensity
            (fun y ↦ ENNReal.ofReal (lgMarginalDensity H' b' R' q y)) := by
      rw [← lgObsMeasure_eq_withDensity H' b' hR θ,
        ← lgActiveKernel_apply H' b' (fun j ↦ (hR j).posSemidef) θ, heq,
        lgActiveKernel_comp_eq_withDensity H' b' hR q]
    have hfun : ∀ y, lgLikelihoodReal H' b' R' θ y = lgMarginalDensity H' b' R' q y :=
      congrFun (continuous_eq_of_withDensity_ofReal_eq
        (continuous_lgLikelihoodReal_comp H' b' R' continuous_const continuous_id)
        (continuous_lgMarginalDensity H' b' hR q)
        (fun y ↦ (lgLikelihoodReal_pos hR H' b' θ y).le)
        (fun y ↦ (lgMarginalDensity_pos_and_le H' b' hR q hq y).1.le) hdens)
    have hg_eq_f : g θ = f θ := by
      simp only [g, f, lgExpectedNegLogMarginal_def, lgExpectedNegLogLikelihood_def]
      congr 1; exact integral_congr_ae (.of_forall fun y ↦ congrArg Real.log (hfun y).symm)
    linarith
  have hM : 0 ≤ ∫ θ, ‖θ‖ ^ 2 ∂q := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨Cg, _, hg_bd⟩ := exists_abs_lgExpectedNegLogMarginal_le H' b' hR hM
  obtain ⟨Cf, _, hf_bd⟩ := exists_abs_lgExpectedNegLogLikelihood_le H' b' hR
  have hg_int : Integrable g q :=
    (((integrable_const (1 : ℝ)).add hq).const_mul Cg).mono'
      (continuous_lgExpectedNegLogMarginal H' b' hR q).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hg_bd q hq le_rfl θ)
  have hf_int : Integrable f q :=
    (((integrable_const (1 : ℝ)).add hq).const_mul Cf).mono'
      (continuous_lgExpectedNegLogLikelihood H' b' hR).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bd θ)
  have hmi_eq : channelMutualInfo q (lgActiveKernel H' b' R') =
      ENNReal.ofReal (∫ θ, (g θ - f θ) ∂q) := by
    rw [channelMutualInfo_eq_lintegral_klDiv]
    simp_rw [hkl_pt]
    exact (ofReal_integral_eq_lintegral_ofReal (hg_int.sub hf_int) (.of_forall hnn)).symm
  refine ⟨by rw [hmi_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hmi_eq, ENNReal.toReal_ofReal (integral_nonneg hnn), integral_sub hg_int hf_int]

end LinearGaussianKernels

/-! ### Section 3: Exact single-stage Gaussian Bayes posterior and closed-form mutual information -/

section SingleStageBayes

variable {ι_θ ι_y : Type*} [Fintype ι_θ] [DecidableEq ι_θ] [Fintype ι_y] [DecidableEq ι_y]

/-- Posterior mean map $\hat{m}(y) = \Sigma_{\mathrm{post}}(\Sigma^{-1} m + \sum_j H_j^\top R_j^{-1}
(y_j - b_j))$ for a single linear-Gaussian observation stage. -/
def lgPosteriorMean {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ)
    (m : EuclideanSpace ℝ ι_θ) (S : Matrix ι_θ ι_θ ℝ) (y : D → EuclideanSpace ℝ ι_y) :
    EuclideanSpace ℝ ι_θ :=
  (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹.toEuclideanLin
    (S⁻¹.toEuclideanLin m +
      ∑ j : D, (H' j).transpose.toEuclideanLin ((R' j)⁻¹.toEuclideanLin (y j - b' j)))

/-- Definitional unfolding of `lgPosteriorMean`. -/
theorem lgPosteriorMean_def {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ)
    (m : EuclideanSpace ℝ ι_θ) (S : Matrix ι_θ ι_θ ℝ) (y : D → EuclideanSpace ℝ ι_y) :
    lgPosteriorMean H' b' R' m S y =
      (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹.toEuclideanLin
        (S⁻¹.toEuclideanLin m +
          ∑ j : D, (H' j).transpose.toEuclideanLin ((R' j)⁻¹.toEuclideanLin (y j - b' j))) := by
  rfl

@[fun_prop]
theorem continuous_lgPosteriorMean {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ)
    (m : EuclideanSpace ℝ ι_θ) (S : Matrix ι_θ ι_θ ℝ) :
    Continuous (lgPosteriorMean H' b' R' m S) := by
  unfold lgPosteriorMean
  refine (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹.toEuclideanLin
    |>.continuous_of_finiteDimensional.comp (continuous_const.add ?_)
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (H' j).transpose.toEuclideanLin.continuous_of_finiteDimensional.comp
      ((R' j)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        ((continuous_apply j).sub continuous_const))

/-- Adjointness of `Matrix.toEuclideanLin` and its transpose on real Euclidean spaces. -/
private lemma inner_toEuclideanLin_transpose {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix β α ℝ) (u : EuclideanSpace ℝ β)
    (v : EuclideanSpace ℝ α) : ⟪u, A.toEuclideanLin v⟫ = ⟪A.transpose.toEuclideanLin u, v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Completing the square for the joint Gaussian quadratic form. -/
private lemma lg_complete_square {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (m : EuclideanSpace ℝ ι_θ) {S : Matrix ι_θ ι_θ ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ ι_θ) (y : D → EuclideanSpace ℝ ι_y) :
    let F_Δ := ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j
    let P_post := S⁻¹ + F_Δ
    let m_hat := lgPosteriorMean H' b' R' m S y
    ⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ +
      ∑ j : D, ⟪y j - ((H' j).toEuclideanLin θ + b' j),
        (R' j)⁻¹.toEuclideanLin (y j - ((H' j).toEuclideanLin θ + b' j))⟫ =
    ⟪θ - m_hat, P_post.toEuclideanLin (θ - m_hat)⟫ +
      (⟪m, S⁻¹.toEuclideanLin m⟫ +
        ∑ j : D, ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin (y j - b' j)⟫ -
        ⟪m_hat, P_post.toEuclideanLin m_hat⟫) := by
  intro F_Δ P_post m_hat
  have hF_psd : F_Δ.PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hR j).posSemidef.inv.conjTranspose_mul_mul_same (H' j)
  have hP_pd : P_post.PosDef := posDef_inv_add_of_posSemidef hS hF_psd
  have hP_mul : P_post * P_post⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P_post (isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne')
  set rhs : EuclideanSpace ℝ ι_θ := S⁻¹.toEuclideanLin m +
    ∑ j : D, (H' j).transpose.toEuclideanLin ((R' j)⁻¹.toEuclideanLin (y j - b' j))
  have hPm : P_post.toEuclideanLin m_hat = rhs := by
    change P_post.toEuclideanLin (P_post⁻¹.toEuclideanLin rhs) = rhs
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hP_mul, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hsymS : ∀ u v : EuclideanSpace ℝ ι_θ,
      ⟪u, S⁻¹.toEuclideanLin v⟫ = ⟪v, S⁻¹.toEuclideanLin u⟫ := fun u v ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian u v).symm.trans
      (real_inner_comm _ _)
  have hsymP : ∀ u v : EuclideanSpace ℝ ι_θ,
      ⟪u, P_post.toEuclideanLin v⟫ = ⟪v, P_post.toEuclideanLin u⟫ := fun u v ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP_pd.isHermitian u v).symm.trans
      (real_inner_comm _ _)
  have hsymR : ∀ j : D, ∀ u v : EuclideanSpace ℝ ι_y,
      ⟪u, (R' j)⁻¹.toEuclideanLin v⟫ = ⟪v, (R' j)⁻¹.toEuclideanLin u⟫ := fun j u v ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hR j).inv.isHermitian u v).symm.trans
      (real_inner_comm _ _)
  have hquadS : ⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ =
      ⟪θ, S⁻¹.toEuclideanLin θ⟫ - 2 * ⟪θ, S⁻¹.toEuclideanLin m⟫ + ⟪m, S⁻¹.toEuclideanLin m⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymS m θ]; ring
  have hquadP : ⟪θ - m_hat, P_post.toEuclideanLin (θ - m_hat)⟫ =
      ⟪θ, P_post.toEuclideanLin θ⟫ - 2 * ⟪θ, rhs⟫ + ⟪m_hat, P_post.toEuclideanLin m_hat⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymP m_hat θ, hPm]; ring
  have hquadY : ∀ j : D,
      ⟪y j - ((H' j).toEuclideanLin θ + b' j),
        (R' j)⁻¹.toEuclideanLin (y j - ((H' j).toEuclideanLin θ + b' j))⟫ =
      ⟪θ, ((H' j).transpose * (R' j)⁻¹ * H' j).toEuclideanLin θ⟫ -
        2 * ⟪θ, (H' j).transpose.toEuclideanLin ((R' j)⁻¹.toEuclideanLin (y j - b' j))⟫ +
        ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin (y j - b' j)⟫ := fun j ↦ by
    have hsub : y j - ((H' j).toEuclideanLin θ + b' j) =
        (y j - b' j) - (H' j).toEuclideanLin θ := by abel
    rw [hsub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hsymR j ((H' j).toEuclideanLin θ) (y j - b' j)]
    have h1 : ⟪(H' j).toEuclideanLin θ, (R' j)⁻¹.toEuclideanLin ((H' j).toEuclideanLin θ)⟫ =
        ⟪θ, ((H' j).transpose * (R' j)⁻¹ * H' j).toEuclideanLin θ⟫ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanLin_toEuclideanLin (H' j) (R' j)⁻¹ θ
    have h2 : ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin ((H' j).toEuclideanLin θ)⟫ =
        ⟪θ, (H' j).transpose.toEuclideanLin ((R' j)⁻¹.toEuclideanLin (y j - b' j))⟫ := by
      rw [hsymR j, real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
    rw [h1, h2]; ring
  have hPθ : ⟪θ, P_post.toEuclideanLin θ⟫ =
      ⟪θ, S⁻¹.toEuclideanLin θ⟫ +
        ∑ j : D, ⟪θ, ((H' j).transpose * (R' j)⁻¹ * H' j).toEuclideanLin θ⟫ := by
    simp only [P_post, F_Δ, map_add, LinearMap.add_apply, inner_add_right, map_sum,
      LinearMap.sum_apply, inner_sum]
  have hrhsθ : ⟪θ, rhs⟫ =
      ⟪θ, S⁻¹.toEuclideanLin m⟫ +
        ∑ j : D, ⟪θ, (H' j).transpose.toEuclideanLin ((R' j)⁻¹.toEuclideanLin (y j - b' j))⟫ := by
    simp only [rhs, inner_add_right, inner_sum]
  simp_rw [hquadY, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hquadS, hquadP, hPθ, hrhsθ]; ring

/-- Pointwise Bayes factorization of the joint Gaussian density. -/
private lemma lg_joint_density_factorization {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (m : EuclideanSpace ℝ ι_θ) {S : Matrix ι_θ ι_θ ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ ι_θ) (y : D → EuclideanSpace ℝ ι_y) :
    let F_Δ := ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j
    let S_post := (S⁻¹ + F_Δ)⁻¹
    let m_hat := lgPosteriorMean H' b' R' m S y
    let m_tilde := lgConstFactor R' * (1 + S * F_Δ).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(⟪m, S⁻¹.toEuclideanLin m⟫ +
        ∑ j : D, ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin (y j - b' j)⟫ -
        ⟪m_hat, (S⁻¹ + F_Δ).toEuclideanLin m_hat⟫) / 2)
    TauCeti.Probability.multivariateGaussianPDFReal m S θ * lgLikelihoodReal H' b' R' θ y =
      m_tilde * TauCeti.Probability.multivariateGaussianPDFReal m_hat S_post θ := by
  intro F_Δ S_post m_hat m_tilde
  have hF_psd : F_Δ.PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hR j).posSemidef.inv.conjTranspose_mul_mul_same (H' j)
  have hP_pd : (S⁻¹ + F_Δ).PosDef := posDef_inv_add_of_posSemidef hS hF_psd
  have hdetS : 0 < S.det := hS.det_pos
  have hdetP : 0 < (S⁻¹ + F_Δ).det := hP_pd.det_pos
  have hinv_inv : S_post⁻¹ = S⁻¹ + F_Δ :=
    Matrix.nonsing_inv_nonsing_inv (S⁻¹ + F_Δ) (isUnit_iff_ne_zero.mpr hdetP.ne')
  have hdet_post : S_post.det = (S⁻¹ + F_Δ).det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet_prod : (1 + S * F_Δ).det ^ (-(1 : ℝ) / 2) * S_post.det ^ (-(1 : ℝ) / 2) =
      S.det ^ (-(1 : ℝ) / 2) := by
    rw [← det_mul_inv_add_eq_det_one_add_mul hS, Real.mul_rpow hdetS.le hdetP.le, hdet_post,
      Real.inv_rpow hdetP.le, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hdetP _).ne', mul_one]
  have hlik_eq : lgLikelihoodReal H' b' R' θ y =
      lgConstFactor R' * Real.exp (-(∑ j : D,
        ⟪y j - ((H' j).toEuclideanLin θ + b' j),
          (R' j)⁻¹.toEuclideanLin (y j - ((H' j).toEuclideanLin θ + b' j))⟫) / 2) := by
    rw [lgLikelihoodReal_def, lgConstFactor_def]
    simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hlik_eq, TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, hinv_inv]
  dsimp only [m_tilde]
  have hsq := lg_complete_square H' b' hR m hS θ y
  have hexp_lhs :
      Real.exp (-⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ / 2) *
        Real.exp (-(∑ j : D, ⟪y j - ((H' j).toEuclideanLin θ + b' j),
          (R' j)⁻¹.toEuclideanLin (y j - ((H' j).toEuclideanLin θ + b' j))⟫) / 2) =
      Real.exp (-(⟪m, S⁻¹.toEuclideanLin m⟫ +
        ∑ j : D, ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin (y j - b' j)⟫ -
        ⟪m_hat, (S⁻¹ + F_Δ).toEuclideanLin m_hat⟫) / 2) *
      Real.exp (-⟪θ - m_hat, (S⁻¹ + F_Δ).toEuclideanLin (θ - m_hat)⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    dsimp only [F_Δ, m_hat] at hsq ⊢; linarith
  calc (2 * π) ^ (-(Fintype.card ι_θ : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ / 2) *
        (lgConstFactor R' * Real.exp (-(∑ j : D, ⟪y j - ((H' j).toEuclideanLin θ + b' j),
          (R' j)⁻¹.toEuclideanLin (y j - ((H' j).toEuclideanLin θ + b' j))⟫) / 2))
      = lgConstFactor R' * (2 * π) ^ (-(Fintype.card ι_θ : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ / 2) *
            Real.exp (-(∑ j : D, ⟪y j - ((H' j).toEuclideanLin θ + b' j),
              (R' j)⁻¹.toEuclideanLin (y j - ((H' j).toEuclideanLin θ + b' j))⟫) / 2)) := by ring
    _ = lgConstFactor R' * (2 * π) ^ (-(Fintype.card ι_θ : ℝ) / 2) *
          ((1 + S * F_Δ).det ^ (-(1 : ℝ) / 2) * S_post.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(⟪m, S⁻¹.toEuclideanLin m⟫ +
            ∑ j : D, ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin (y j - b' j)⟫ -
            ⟪m_hat, (S⁻¹ + F_Δ).toEuclideanLin m_hat⟫) / 2) *
            Real.exp (-⟪θ - m_hat, (S⁻¹ + F_Δ).toEuclideanLin (θ - m_hat)⟫ / 2)) := by
          rw [hdet_prod, hexp_lhs]
    _ = _ := by ring

/-- Exact Gaussian posterior kernel `y ↦ N(m̂(y), (S⁻¹ + F_Δ)⁻¹)` for a single active stage. -/
def lgPosteriorKernel {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ)
    (m : EuclideanSpace ℝ ι_θ) (S : Matrix ι_θ ι_θ ℝ) :
    Kernel (D → EuclideanSpace ℝ ι_y) (EuclideanSpace ℝ ι_θ) :=
  additiveNoiseKernel (continuous_lgPosteriorMean H' b' R' m S).measurable
    (multivariateGaussian (0 : EuclideanSpace ℝ ι_θ)
      (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹)

theorem lgPosteriorKernel_def {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ)
    (m : EuclideanSpace ℝ ι_θ) (S : Matrix ι_θ ι_θ ℝ) :
    lgPosteriorKernel H' b' R' m S =
      additiveNoiseKernel (continuous_lgPosteriorMean H' b' R' m S).measurable
        (multivariateGaussian (0 : EuclideanSpace ℝ ι_θ)
          (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹) := by rfl

instance isMarkovKernel_lgPosteriorKernel {D : Type*} [Fintype D]
    (H' : D → Matrix ι_y ι_θ ℝ) (b' : D → EuclideanSpace ℝ ι_y) (R' : D → Matrix ι_y ι_y ℝ)
    (m : EuclideanSpace ℝ ι_θ) (S : Matrix ι_θ ι_θ ℝ) :
    IsMarkovKernel (lgPosteriorKernel H' b' R' m S) := by
  rw [lgPosteriorKernel_def]; infer_instance

theorem lgPosteriorKernel_apply {D : Type*} [Fintype D] (H' : D → Matrix ι_y ι_θ ℝ)
    (b' : D → EuclideanSpace ℝ ι_y) {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (m : EuclideanSpace ℝ ι_θ) {S : Matrix ι_θ ι_θ ℝ} (hS : S.PosDef)
    (y : D → EuclideanSpace ℝ ι_y) :
    lgPosteriorKernel H' b' R' m S y =
      multivariateGaussian (lgPosteriorMean H' b' R' m S y)
        (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹ := by
  have hF_psd : (∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hR j).posSemidef.inv.conjTranspose_mul_mul_same (H' j)
  have hS_post := (posDef_inv_add_of_posSemidef hS hF_psd).inv.posSemidef
  rw [lgPosteriorKernel_def, additiveNoiseKernel_apply]
  have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι_θ)
    hS_post (lgPosteriorMean H' b' R' m S y) 1
  simpa only [one_smul, one_pow, add_zero] using hm

/-- **Exact single-stage Gaussian Bayes posterior theorem**: for a Gaussian prior
$\pi = \mathcal{N}(m, \Sigma)$ and active linear-Gaussian observation kernel `lgActiveKernel`,
the Bayesian posterior kernel agrees almost everywhere with
$y \mapsto \mathcal{N}(\hat{m}(y), (\Sigma^{-1} + F_\Delta)^{-1})$. -/
theorem ae_posterior_lgActiveKernel_multivariateGaussian {D : Type*} [Fintype D]
    (H' : D → Matrix ι_y ι_θ ℝ) (b' : D → EuclideanSpace ℝ ι_y)
    {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (m : EuclideanSpace ℝ ι_θ) {S : Matrix ι_θ ι_θ ℝ} (hS : S.PosDef) :
    ∀ᵐ y ∂((lgActiveKernel H' b' R') ∘ₘ multivariateGaussian m S),
      ((lgActiveKernel H' b' R') † (multivariateGaussian m S)) y =
        multivariateGaussian (lgPosteriorMean H' b' R' m S y)
          (S⁻¹ + ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹ := by
  set F_Δ := ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j
  set S_post := (S⁻¹ + F_Δ)⁻¹
  have hF_psd : F_Δ.PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hR j).posSemidef.inv.conjTranspose_mul_mul_same (H' j)
  have hS_post_pd : S_post.PosDef := (posDef_inv_add_of_posSemidef hS hF_psd).inv
  let m_tilde : (D → EuclideanSpace ℝ ι_y) → ℝ := fun y ↦
    let m_hat := lgPosteriorMean H' b' R' m S y
    lgConstFactor R' * (1 + S * F_Δ).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(⟪m, S⁻¹.toEuclideanLin m⟫ +
        ∑ j : D, ⟪y j - b' j, (R' j)⁻¹.toEuclideanLin (y j - b' j)⟫ -
        ⟪m_hat, (S⁻¹ + F_Δ).toEuclideanLin m_hat⟫) / 2)
  have hm_tilde_eq : ∀ y, lgMarginalDensity H' b' R' (multivariateGaussian m S) y = m_tilde y := by
    intro y
    rw [lgMarginalDensity_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
        (.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m S _)]
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
      lg_joint_density_factorization H' b' hR m hS _ y]
    rw [integral_const_mul]
    have h1 : (∫⁻ θ, TauCeti.Probability.multivariateGaussianPDF
        (lgPosteriorMean H' b' R' m S y) S_post θ ∂volume) = 1 := by
      have hprob := (inferInstance : IsProbabilityMeasure
        (multivariateGaussian (lgPosteriorMean H' b' R' m S y) S_post)).measure_univ
      rwa [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_post_pd,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal
        (lgPosteriorMean H' b' R' m S y) S_post) volume := by
      refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable,
        ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun θ ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal
          (lgPosteriorMean H' b' R' m S y) S_post θ‖ₑ) =
          TauCeti.Probability.multivariateGaussianPDF (lgPosteriorMean H' b' R' m S y) S_post := by
        ext θ
        rw [Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
          TauCeti.Probability.multivariateGaussianPDF_def]
      rw [heq, h1]; exact ENNReal.one_lt_top
    have hof := ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun θ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
    have h1' : ∫⁻ θ : EuclideanSpace ℝ ι_θ, ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (lgPosteriorMean H' b' R' m S y) S_post θ)
        ∂volume = 1 := by
      simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using h1
    rw [h1'] at hof; rw [ENNReal.ofReal_eq_one.mp hof, mul_one]
  let κ_post := lgPosteriorKernel H' b' R' m S
  have hcomp_eq :
      ((lgActiveKernel H' b' R') ∘ₘ multivariateGaussian m S) ⊗ₘ
          ((lgActiveKernel H' b' R') † (multivariateGaussian m S)) =
        ((lgActiveKernel H' b' R') ∘ₘ multivariateGaussian m S) ⊗ₘ κ_post := by
    rw [compProd_posterior_eq_map_swap]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf measurable_swap,
      Measure.lintegral_compProd (f := fun p ↦ f p.swap) (hf.comp measurable_swap),
      Measure.lintegral_compProd hf]
    dsimp only [κ_post]
    have hpost_dens : ∀ y : D → EuclideanSpace ℝ ι_y,
        lgPosteriorKernel H' b' R' m S y =
          volume.withDensity
            (TauCeti.Probability.multivariateGaussianPDF (lgPosteriorMean H' b' R' m S y) S_post) :=
      fun y ↦ by
        rw [lgPosteriorKernel_apply H' b' hR m hS y]
        exact TauCeti.Probability.multivariateGaussian_eq_withDensity hS_post_pd _
    simp_rw [lgActiveKernel_apply H' b' (fun j ↦ (hR j).posSemidef),
      lgObsMeasure_eq_withDensity H' b' hR, hpost_dens]
    rw [lgActiveKernel_comp_eq_withDensity H' b' hR (multivariateGaussian m S)]
    nth_rw 1 [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
    dsimp only [Prod.swap]
    have hL :
        ∫⁻ θ, ∫⁻ y, f (y, θ) ∂(volume.withDensity fun y ↦
            ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y))
          ∂(volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) =
        ∫⁻ θ, ∫⁻ y, ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal m S θ *
            lgLikelihoodReal H' b' R' θ y) * f (y, θ) ∂volume ∂volume := by
      have hinner : ∀ θ,
          ∫⁻ y, f (y, θ) ∂(volume.withDensity fun y ↦
              ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y)) =
            ∫⁻ y, ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y) * f (y, θ) ∂volume := fun θ ↦
        lintegral_withDensity_eq_lintegral_mul volume
          (continuous_lgLikelihoodReal_comp H' b' R' continuous_const continuous_id
            |>.measurable.ennreal_ofReal)
          (hf.comp (measurable_id.prodMk measurable_const))
      simp_rw [hinner]
      have hgL : Measurable (fun θ ↦ ∫⁻ y, ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y) *
          f (y, θ) ∂volume) := by
        have h1 : Measurable (fun p : EuclideanSpace ℝ ι_θ × (D → EuclideanSpace ℝ ι_y) ↦
            ENNReal.ofReal (lgLikelihoodReal H' b' R' p.1 p.2) * f (p.2, p.1)) :=
          (continuous_lgLikelihoodReal_uncurry H' b' R').measurable.ennreal_ofReal.mul
            (hf.comp measurable_swap)
        exact h1.lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF m S) hgL]
      refine lintegral_congr fun θ ↦ ?_
      have hyL : Measurable (fun y ↦ ENNReal.ofReal (lgLikelihoodReal H' b' R' θ y) * f (y, θ)) :=
        (continuous_lgLikelihoodReal_comp H' b' R' continuous_const
          continuous_id).measurable.ennreal_ofReal.mul
          (hf.comp (measurable_id.prodMk measurable_const))
      rw [Pi.mul_apply, ← lintegral_const_mul _ hyL]
      refine lintegral_congr fun y ↦ ?_
      rw [← mul_assoc, TauCeti.Probability.multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S θ)]
    have hR' :
        ∫⁻ y, ∫⁻ θ, f (y, θ) ∂(volume.withDensity
            (TauCeti.Probability.multivariateGaussianPDF (lgPosteriorMean H' b' R' m S y) S_post))
          ∂(volume.withDensity fun y ↦
            ENNReal.ofReal (lgMarginalDensity H' b' R' (multivariateGaussian m S) y)) =
        ∫⁻ y, ∫⁻ θ, ENNReal.ofReal
          (lgMarginalDensity H' b' R' (multivariateGaussian m S) y *
            TauCeti.Probability.multivariateGaussianPDFReal
              (lgPosteriorMean H' b' R' m S y) S_post θ) * f (y, θ) ∂volume ∂volume := by
      have hinner : ∀ y,
          ∫⁻ θ, f (y, θ) ∂(volume.withDensity
              (TauCeti.Probability.multivariateGaussianPDF
                (lgPosteriorMean H' b' R' m S y) S_post)) =
            ∫⁻ θ, TauCeti.Probability.multivariateGaussianPDF
              (lgPosteriorMean H' b' R' m S y) S_post θ * f (y, θ) ∂volume := fun y ↦
        lintegral_withDensity_eq_lintegral_mul volume
          (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
          (hf.comp (measurable_const.prodMk measurable_id))
      simp_rw [hinner]
      have hpdf_joint : Measurable (fun p : (D → EuclideanSpace ℝ ι_y) × EuclideanSpace ℝ ι_θ ↦
          TauCeti.Probability.multivariateGaussianPDF
            (lgPosteriorMean H' b' R' m S p.1) S_post p.2) := by
        simp_rw [TauCeti.Probability.multivariateGaussianPDF_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def]
        refine ((continuous_const.mul (Real.continuous_exp.comp ?_)).measurable).ennreal_ofReal
        refine (Continuous.inner ?_ ?_).neg.div_const 2
        · exact continuous_snd.sub ((continuous_lgPosteriorMean H' b' R' m S).comp continuous_fst)
        · exact S_post⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
            (continuous_snd.sub ((continuous_lgPosteriorMean H' b' R' m S).comp continuous_fst))
      have hgR : Measurable (fun y ↦ ∫⁻ θ, TauCeti.Probability.multivariateGaussianPDF
          (lgPosteriorMean H' b' R' m S y) S_post θ * f (y, θ) ∂volume) := by
        have h1 : Measurable (fun p : (D → EuclideanSpace ℝ ι_y) × EuclideanSpace ℝ ι_θ ↦
            TauCeti.Probability.multivariateGaussianPDF
              (lgPosteriorMean H' b' R' m S p.1) S_post p.2 * f p) := hpdf_joint.mul hf
        exact h1.lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul volume
        ((continuous_lgMarginalDensity H' b' hR _).measurable.ennreal_ofReal) hgR]
      refine lintegral_congr fun y ↦ ?_
      have hθR : Measurable (fun θ ↦ TauCeti.Probability.multivariateGaussianPDF
          (lgPosteriorMean H' b' R' m S y) S_post θ * f (y, θ)) :=
        (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).mul
          (hf.comp (measurable_const.prodMk measurable_id))
      rw [Pi.mul_apply, ← lintegral_const_mul _ hθR]
      refine lintegral_congr fun θ ↦ ?_
      have hm_nn : 0 ≤ lgMarginalDensity H' b' R' (multivariateGaussian m S) y := by
        rw [lgMarginalDensity_def]
        exact integral_nonneg fun θ' ↦ (lgLikelihoodReal_pos hR H' b' θ' y).le
      rw [← mul_assoc, TauCeti.Probability.multivariateGaussianPDF_def, ← ENNReal.ofReal_mul hm_nn]
    rw [hL, hR']
    have hmeas_swap : Measurable (fun p : EuclideanSpace ℝ ι_θ × (D → EuclideanSpace ℝ ι_y) ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S p.1 *
          lgLikelihoodReal H' b' R' p.1 p.2) * f (p.2, p.1)) :=
      (((TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).comp measurable_fst).mul
        (continuous_lgLikelihoodReal_uncurry H' b' R').measurable).ennreal_ofReal.mul
        (hf.comp measurable_swap)
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun θ ↦ ?_
    rw [lg_joint_density_factorization H' b' hR m hS θ y, hm_tilde_eq y]
  filter_upwards [Kernel.ae_eq_of_compProd_eq hcomp_eq] with y hy
  rw [hy, lgPosteriorKernel_apply H' b' hR m hS y]

/-- **Single-stage closed-form linear-Gaussian mutual information**:
$I(\mathcal{N}(m, \Sigma), \kappa_{\mathrm{LG}}) = \frac{1}{2} \log \det(I + \Sigma F_\Delta)$. -/
theorem channelMutualInfo_multivariateGaussian_lgActiveKernel {D : Type*} [Fintype D]
    (H' : D → Matrix ι_y ι_θ ℝ) (b' : D → EuclideanSpace ℝ ι_y)
    {R' : D → Matrix ι_y ι_y ℝ} (hR : ∀ j : D, (R' j).PosDef)
    (m : EuclideanSpace ℝ ι_θ) {S : Matrix ι_θ ι_θ ℝ} (hS : S.PosDef) :
    channelMutualInfo (multivariateGaussian m S) (lgActiveKernel H' b' R') =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + S * ∑ j : D,
        (H' j).transpose * (R' j)⁻¹ * H' j).det) := by
  set F_Δ := ∑ j : D, (H' j).transpose * (R' j)⁻¹ * H' j
  set S_post := (S⁻¹ + F_Δ)⁻¹
  have hF_psd : F_Δ.PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hR j).posSemidef.inv.conjTranspose_mul_mul_same (H' j)
  have hS_post_pd : S_post.PosDef := (posDef_inv_add_of_posSemidef hS hF_psd).inv
  have hdet_ratio : S.det / S_post.det = (1 + S * F_Δ).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_inv_eq_mul,
      det_mul_inv_add_eq_det_one_add_mul hS]
  let μ_marg := (lgActiveKernel H' b' R') ∘ₘ multivariateGaussian m S
  let κ_post := lgPosteriorKernel H' b' R' m S
  have hpost_kl : ∀ᵐ y ∂μ_marg,
      klDiv (((lgActiveKernel H' b' R') † (multivariateGaussian m S)) y)
        (multivariateGaussian m S) =
        ENNReal.ofReal (2⁻¹ * (Real.log (1 + S * F_Δ).det - (Fintype.card ι_θ : ℝ) +
          ((S⁻¹ * S_post).trace +
            ⟪m - lgPosteriorMean H' b' R' m S y,
              S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫))) := by
    filter_upwards [ae_posterior_lgActiveKernel_multivariateGaussian H' b' hR m hS] with y hy
    rw [hy, InformationTheory.klDiv_multivariateGaussian _ _ hS_post_pd hS, hdet_ratio]
    congr 1; ring
  have hjoint_swap :
      ((multivariateGaussian m S) ⊗ₘ (lgActiveKernel H' b' R')).map Prod.swap =
        μ_marg ⊗ₘ κ_post := by
    rw [← compProd_posterior_eq_map_swap]
    refine Measure.compProd_congr ?_
    filter_upwards [ae_posterior_lgActiveKernel_multivariateGaussian H' b' hR m hS] with y hy
    rw [hy, lgPosteriorKernel_apply H' b' hR m hS y]
  have hq_nn : ∀ θ : EuclideanSpace ℝ ι_θ, 0 ≤ ⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫ := fun θ ↦
    inner_toEuclideanLin_nonneg_of_posSemidef hS.inv.posSemidef (θ - m)
  let q_enn : EuclideanSpace ℝ ι_θ → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal ⟪θ - m, S⁻¹.toEuclideanLin (θ - m)⟫
  have hq_meas : Measurable q_enn :=
    (((continuous_id.sub continuous_const).inner
      (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))).measurable).ennreal_ofReal
  have hE_lhs : ∫⁻ θ, q_enn θ ∂(multivariateGaussian m S) =
      ENNReal.ofReal (Fintype.card ι_θ : ℝ) := by
    have hint := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (IsGaussian.memLp_two_id (μ := multivariateGaussian m S)) S⁻¹ m
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hq_nn),
      InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
        hS.inv.isHermitian m,
      integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef,
      Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
  have hE_rhs : ∫⁻ θ, q_enn θ ∂(multivariateGaussian m S) =
      ∫⁻ y, ENNReal.ofReal ((S⁻¹ * S_post).trace +
        ⟪m - lgPosteriorMean H' b' R' m S y,
          S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫) ∂μ_marg := by
    have h1 : ∫⁻ θ, q_enn θ ∂(multivariateGaussian m S) =
        ∫⁻ p, q_enn p.2 ∂(((multivariateGaussian m S) ⊗ₘ (lgActiveKernel H' b' R')).map
          Prod.swap) := by
      rw [lintegral_map (f := fun p : (D → EuclideanSpace ℝ ι_y) × EuclideanSpace ℝ ι_θ ↦ q_enn p.2)
          (hq_meas.comp measurable_snd) measurable_swap]
      simp only [Prod.snd_swap]
      rw [Measure.lintegral_compProd
          (f := fun p : EuclideanSpace ℝ ι_θ × (D → EuclideanSpace ℝ ι_y) ↦ q_enn p.1)
          (hq_meas.comp measurable_fst)]
      simp only [lintegral_const, measure_univ, mul_one]
    rw [h1, hjoint_swap, Measure.lintegral_compProd
      (f := fun p : (D → EuclideanSpace ℝ ι_y) × EuclideanSpace ℝ ι_θ ↦ q_enn p.2)
      (hq_meas.comp measurable_snd)]
    refine lintegral_congr fun y ↦ ?_
    rw [lgPosteriorKernel_apply H' b' hR m hS y]
    have hint := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (IsGaussian.memLp_two_id (μ := multivariateGaussian (lgPosteriorMean H' b' R' m S y) S_post))
      S⁻¹ m
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hq_nn),
      InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
        hS.inv.isHermitian m,
      integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS_post_pd.posSemidef]
    congr 1
    have hneg : lgPosteriorMean H' b' R' m S y - m = -(m - lgPosteriorMean H' b' R' m S y) := by
      abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have htr_nn : 0 ≤ (S⁻¹ * S_post).trace := by
    have htr := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S_post)) hS.inv.isHermitian 0
    rw [integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_post_pd.posSemidef,
      sub_zero, map_zero, inner_zero_right, add_zero] at htr
    rw [← htr]
    exact integral_nonneg fun x ↦ inner_toEuclideanLin_nonneg_of_posSemidef hS.inv.posSemidef _
  have hquad_y_nn : ∀ y, 0 ≤ ⟪m - lgPosteriorMean H' b' R' m S y,
      S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫ := fun y ↦
    inner_toEuclideanLin_nonneg_of_posSemidef hS.inv.posSemidef _
  have hquad_y_int : Integrable (fun y ↦ (S⁻¹ * S_post).trace +
      ⟪m - lgPosteriorMean H' b' R' m S y,
        S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫) μ_marg := by
    refine ⟨(continuous_const.add ((continuous_const.sub
      (continuous_lgPosteriorMean H' b' R' m S)).inner
      (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_const.sub (continuous_lgPosteriorMean H' b' R' m S))))).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun y ↦ ‖(S⁻¹ * S_post).trace +
        ⟪m - lgPosteriorMean H' b' R' m S y,
          S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫‖ₑ) =
        fun y ↦ ENNReal.ofReal ((S⁻¹ * S_post).trace +
          ⟪m - lgPosteriorMean H' b' R' m S y,
            S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫) := by
      ext y; exact Real.eNorm_eq_ofReal (add_nonneg htr_nn (hquad_y_nn y))
    rw [hEq, ← hE_rhs, hE_lhs]; exact ENNReal.ofReal_lt_top
  have hsum_val :
      ∫ y, ((S⁻¹ * S_post).trace +
        ⟪m - lgPosteriorMean H' b' R' m S y,
          S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫) ∂μ_marg =
      (Fintype.card ι_θ : ℝ) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hquad_y_int
      (.of_forall fun y ↦ add_nonneg htr_nn (hquad_y_nn y))
    rw [← hE_rhs, hE_lhs] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun y ↦ add_nonneg htr_nn (hquad_y_nn y)) (Nat.cast_nonneg _)).mp hof
  have hkl_int : Integrable (fun y ↦ 2⁻¹ * (Real.log (1 + S * F_Δ).det - (Fintype.card ι_θ : ℝ) +
      ((S⁻¹ * S_post).trace + ⟪m - lgPosteriorMean H' b' R' m S y,
        S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫))) μ_marg :=
    ((integrable_const _).add hquad_y_int).const_mul 2⁻¹
  have hkl_nn : ∀ y, 0 ≤ 2⁻¹ * (Real.log (1 + S * F_Δ).det - (Fintype.card ι_θ : ℝ) +
      ((S⁻¹ * S_post).trace + ⟪m - lgPosteriorMean H' b' R' m S y,
        S⁻¹.toEuclideanLin (m - lgPosteriorMean H' b' R' m S y)⟫)) := fun y ↦ by
    have hkl_eq := InformationTheory.toReal_klDiv_multivariateGaussian
      (lgPosteriorMean H' b' R' m S y) m hS_post_pd hS
    rw [hdet_ratio] at hkl_eq
    have hnn : 0 ≤ (klDiv (multivariateGaussian (lgPosteriorMean H' b' R' m S y) S_post)
        (multivariateGaussian m S)).toReal := ENNReal.toReal_nonneg
    linarith
  have hpost_rep : channelMutualInfo (multivariateGaussian m S) (lgActiveKernel H' b' R') =
      ∫⁻ y, klDiv (((lgActiveKernel H' b' R') † (multivariateGaussian m S)) y)
        (multivariateGaussian m S) ∂μ_marg := by
    simpa only [eigObjective_def] using
      eigObjective_eq_lintegral_klDiv_posterior (multivariateGaussian m S) (lgActiveKernel H' b' R')
  rw [hpost_rep, lintegral_congr_ae hpost_kl,
    ← ofReal_integral_eq_lintegral_ofReal hkl_int (.of_forall hkl_nn),
    integral_const_mul, integral_add (integrable_const _) hquad_y_int,
    integral_const, probReal_univ, one_smul, hsum_val]
  congr 1; ring

/-- Single-stage closed-form mutual information for the binary-weighted cemetery kernel
`lgStageObsKernel`:
$I(\mathcal{N}(m, \Sigma), \kappa_i) = \frac{1}{2} \log \det(I + \Sigma F_i^\Delta)$. -/
theorem channelMutualInfo_multivariateGaussian_lgStageObsKernel {d : Type*} [Fintype d]
    [DecidableEq d] (H_i : d → Matrix ι_y ι_θ ℝ) (b_i : d → EuclideanSpace ℝ ι_y)
    {R_i : d → Matrix ι_y ι_y ℝ} (hR : ∀ j : d, (R_i j).PosDef)
    (w_i : d → ℝ) (hw_bin : ∀ j, w_i j = 0 ∨ w_i j = 1)
    (hw_i : ∀ j, w_i j ∈ Icc (0 : ℝ) 1 := mem_Icc_of_binary hw_bin)
    (m : EuclideanSpace ℝ ι_θ) {S : Matrix ι_θ ι_θ ℝ} (hS : S.PosDef) :
    channelMutualInfo (multivariateGaussian m S) (lgStageObsKernel H_i b_i R_i w_i hw_i) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + S * stageFIMIncrement w_i H_i R_i).det) := by
  classical
  let H' : {j : d // w_i j = 1} → Matrix ι_y ι_θ ℝ := fun j ↦ H_i j.1
  let b' : {j : d // w_i j = 1} → EuclideanSpace ℝ ι_y := fun j ↦ b_i j.1
  let R' : {j : d // w_i j = 1} → Matrix ι_y ι_y ℝ := fun j ↦ R_i j.1
  rw [channelMutualInfo_lgStageObsKernel_eq_lgActiveKernel _ H_i b_i R_i w_i hw_bin hw_i,
    channelMutualInfo_multivariateGaussian_lgActiveKernel H' b' (fun j ↦ hR j.1) m hS,
    stageFIMIncrement_eq_sum_active w_i hw_bin H_i R_i]

end SingleStageBayes

end Papers.arxiv_2603_26431
